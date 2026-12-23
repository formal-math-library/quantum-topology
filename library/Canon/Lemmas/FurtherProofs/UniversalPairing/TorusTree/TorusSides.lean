/-
The sides of the tori of a tree are known by their groups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.SideMatching

/-!
# The sides of tori

The edges of a tree of tori are the lifted tori.  A torus with the twisted line bundle over the
Klein bottle on one side belongs to two edges, which are exchanged at a Klein vertex.  At all other
vertices the groups of the edges are different.  Then the two sides of a torus are the only edges
with its group, and this group is its own centraliser.

## Main results

* `UniversalPairing.IsTorusTree.isSeparated`: the sides of the tori are known by their groups.
-/

open Function MulAction SimpleGraph

namespace UniversalPairing

variable {Z X : Type} {V W : Type*} [Group Z] [Group X] [MulAction X V] {T : SimpleGraph V}

/-- An element that fixes two vertices of a tree fixes those between them. -/
theorem smul_eq_of_mem_support (hT : T.IsTree)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) {v w c : V} {p : T.Walk v w}
    (hp : p.IsPath) {x : X} (hv : x • v = v) (hw : x • w = w) (hc : c ∈ p.support) : x • c = c := by
  let f : T →g T := ⟨fun a => x • a, fun h => hadj x h⟩
  have hpf : ((p.map f).copy hv hw).IsPath := by
    rw [Walk.isPath_copy]
    exact hp.map (MulAction.injective x)
  have he := congrArg Walk.support ((hT.existsUnique_path v w).unique hpf hp)
  rw [Walk.support_copy, Walk.support_map] at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  simpa [f] using List.getElem_of_eq he (i := i) (by simpa using hi)

namespace IsTorusTree

variable {E : EdgeMarks V W} (hT : IsTorusTree X E.tree)
include hT

/-- Elements that fix an edge commute. -/
theorem commute_of_smul_eq {a b : V} (hab : E.tree.Adj a b) {x y : X} (hx : x • (a, b) = (a, b))
    (hy : y • (a, b) = (a, b)) : Commute x y := by
  obtain ⟨e⟩ := hT.edge hab
  exact congrArg Subtype.val (e.injective (show
    e (⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩ *
      ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩) =
    e (⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩ *
      ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩) by rw [map_mul, map_mul, mul_comm]))

/-- Elements that fix two vertices commute. -/
theorem eq_of_not_commute {v w : V} {x y : X} (hxv : x • v = v) (hyv : y • v = v) (hxw : x • w = w)
    (hyw : y • w = w) (hxy : ¬ Commute x y) : v = w := by
  obtain ⟨p, hp, -⟩ := hT.isTree.existsUnique_path v w
  cases p with
  | nil => rfl
  | @cons _ c _ h p =>
    have hc : c ∈ (Walk.cons h p).support := List.mem_cons_of_mem _ p.start_mem_support
    exact absurd (hT.commute_of_smul_eq h
      (Prod.ext hxv (smul_eq_of_mem_support hT.isTree hT.smul_adj hp hxv hxw hc))
      (Prod.ext hyv (smul_eq_of_mem_support hT.isTree hT.smul_adj hp hyv hyw hc))) hxy

variable (hK : ∀ v ∉ E.inner ∪ E.outer, IsKleinVertex X E.tree v)
  (hadj : ∀ a b, E.tree.Adj a b → a ∈ E.inner ∪ E.outer ∨ b ∈ E.inner ∪ E.outer)
  (hone : ∀ v ∈ E.inner ∪ E.outer, ∀ a b, E.tree.Adj v a → E.tree.Adj v b →
    (∀ x : X, x • v = v → x • a = a → x • b = b) → a = b)

include hK in
/-- The two sides of a torus have the same group. -/
theorem stabilizer_eq_of_isOpposite {d d' : V × V} (hd : E.IsOpposite d d') :
    stabilizer X d' = stabilizer X d := by
  obtain ⟨h1, h2, -, -, hne, rfl | ⟨h3, h4⟩⟩ := hd
  · ext x
    exact smul_swap_eq_iff (c := d) (c' := d)
  · obtain ⟨a, v⟩ := d
    obtain ⟨b, v'⟩ := d'
    obtain rfl : v = v' := h3
    obtain ⟨k, hk, hka, hall, -⟩ := (hK v h4).exists_exchange hT.smul_adj h1.symm
    obtain rfl : b = k • a := (hall b h2.symm).resolve_left (Ne.symm hne)
    have hadj' : ∀ {x : X} {c : V}, x • v = v → E.tree.Adj v c → x • c = a ∨ x • c = k • a :=
      fun {x c} hx hc => hall _ (by simpa only [hx] using hT.smul_adj x hc)
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hxv : x • v = v := congrArg Prod.snd hx
      have hxk : x • k • a = k • a := congrArg Prod.fst hx
      exact Prod.ext ((hadj' hxv h1.symm).resolve_right fun h =>
        hka (smul_left_cancel x (hxk.trans h.symm))) hxv
    · have hxv : x • v = v := congrArg Prod.snd hx
      have hxa : x • a = a := congrArg Prod.fst hx
      exact Prod.ext ((hadj' hxv h2.symm).resolve_left fun h =>
        hka (smul_left_cancel x (h.trans hxa.symm))) hxv

include hK hone in
/-- No other side of a torus has the group of a torus. -/
theorem eq_or_eq_of_stabilizer_eq {d d' f : V × V} (hd : E.IsOpposite d d') (hf : E.IsSide f)
    (h : stabilizer X f = stabilizer X d) : f = d ∨ f = d' := by
  have hd' := hT.stabilizer_eq_of_isOpposite hK hd
  obtain ⟨hda, hda', hdm, hdm', hne, hsw⟩ := hd
  obtain ⟨a, b⟩ := d
  obtain ⟨a₂, b₂⟩ := f
  obtain ⟨hfa, hfm⟩ := hf
  dsimp only at hda hdm hne hsw hfa hfm
  obtain ⟨p, hp, -⟩ := hT.isTree.existsUnique_path a a₂
  have hfix : ∀ c ∈ p.support, ∀ x : X, x • (a, b) = (a, b) → x • c = c := fun c hc x hx =>
    smul_eq_of_mem_support hT.isTree hT.smul_adj hp (congrArg Prod.fst hx)
      (congrArg Prod.fst (h.ge hx)) hc
  cases p with
  | nil =>
    rw [hone a hdm b b₂ hda hfa fun x hx hx' => congrArg Prod.snd (h.ge (Prod.ext hx hx'))]
    exact .inl rfl
  | @cons _ c _ h1 p =>
    obtain rfl : b = c := hone a hdm b c hda h1 fun x hx hx' =>
      hfix c (List.mem_cons_of_mem _ p.start_mem_support) x (Prod.ext hx hx')
    cases p with
    | nil =>
      have h2 : b₂ = a := hone b hfm b₂ a hfa hda.symm fun x hx hx' =>
        congrArg Prod.fst (h.le (Prod.ext hx hx'))
      rw [hsw.resolve_right fun h3 => h3.2 hfm, h2]
      exact .inr rfl
    | @cons _ c _ h2 p =>
      have hca : a ≠ c := fun hca => ((Walk.cons_isPath_iff _ _).1 hp).2
        (List.mem_cons_of_mem _ (hca ▸ p.start_mem_support))
      have hb : b ∉ E.inner ∪ E.outer := fun hb => hca (hone b hb a c hda.symm h2 fun x hx hx' =>
        hfix c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p.start_mem_support)) x
          (Prod.ext hx' hx))
      obtain ⟨h3, -⟩ := hsw.resolve_left fun h3 => hb (by rw [h3] at hdm'; exact hdm')
      obtain ⟨a', b'⟩ := d'
      obtain rfl : b = b' := h3
      obtain ⟨k, -, -, hall, -⟩ := (hK b hb).exists_exchange hT.smul_adj hda.symm
      obtain rfl : c = a' := ((hall c h2).resolve_left (Ne.symm hca)).trans
        ((hall a' hda'.symm).resolve_left (Ne.symm hne)).symm
      cases p with
      | nil =>
        rw [hone _ hdm' b b₂ hda' hfa fun x hx hx' =>
          congrArg Prod.snd (h.ge (hd'.le (Prod.ext hx hx')))]
        exact .inr rfl
      | @cons _ e _ h4 p =>
        have h5 : b = e := hone c hdm' b e hda' h4 fun x hx hx' => hfix e (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p.start_mem_support))) x
            (hd'.le (Prod.ext hx hx'))
        exact absurd (List.mem_cons_of_mem _ (h5 ▸ p.start_mem_support))
          ((Walk.cons_isPath_iff _ _).1 ((Walk.cons_isPath_iff _ _).1 hp).1).2

include hK hadj in
/-- Each torus has another side. -/
theorem exists_isOpposite {d : V × V} (hd : E.IsSide d) : ∃ d', E.IsOpposite d d' := by
  by_cases h1 : d.2 ∈ E.inner ∪ E.outer
  · exact ⟨d.swap, hd.1, hd.1.symm, hd.2, h1, hd.1.ne, .inl rfl⟩
  · obtain ⟨k, hk, hka, -⟩ := (hK _ h1).exists_exchange hT.smul_adj hd.1.symm
    have h2 := (hT.smul_adj k hd.1.symm).symm
    rw [hk] at h2
    exact ⟨(k • d.1, d.2), hd.1, h2, hd.2, (hadj _ _ h2).resolve_right h1, Ne.symm hka,
      .inr ⟨rfl, h1⟩⟩

include hK hadj hone in
/-- The group of a torus is its own centraliser. -/
theorem smul_eq_of_forall_commute {d : V × V} (hd : E.IsSide d) {x : X}
    (hx : ∀ y : X, y • d = d → Commute x y) (hxd : E.IsSide (x • d)) : x • d = d := by
  obtain ⟨d', hd'⟩ := hT.exists_isOpposite hK hadj hd
  refine (hT.eq_or_eq_of_stabilizer_eq hK hone hd' hxd ?_).resolve_right fun h1 => ?_
  · ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have h2 : (x⁻¹ * y * x) • d = d := by
        rw [mul_smul, mul_smul, show y • x • d = x • d from hy, inv_smul_smul]
      have h3 : y = x⁻¹ * y * x := mul_right_cancel (b := x) (by rw [← (hx _ h2).eq]; group)
      exact h3 ▸ h2
    · rw [mem_stabilizer_iff, smul_smul, ← (hx y hy).eq, mul_smul, show y • d = d from hy]
  · rcases hd'.swap_or with h2 | ⟨h2, h3⟩
    · rw [h2] at h1
      exact hT.smul_ne x hd.1 (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    · obtain ⟨k, hk, hka, hall, y, hy, hya, hyk⟩ := (hK _ h3).exists_exchange hT.smul_adj hd.1.symm
      have h4 : d'.1 = k • d.1 := (hall d'.1 (h2 ▸ hd'.adj_right.symm)).resolve_left hd'.ne.symm
      have h5 : x • d.1 = k • d.1 := (congrArg Prod.fst h1).trans h4
      have h6 : x • d.2 = k • d.2 := ((congrArg Prod.snd h1).trans h2.symm).trans hk.symm
      have h7 := hT.commute_of_smul_eq hd.1 (x := k⁻¹ * x) (y := y)
        (Prod.ext (show (k⁻¹ * x) • d.1 = d.1 by rw [mul_smul, h5, inv_smul_smul])
          (show (k⁻¹ * x) • d.2 = d.2 by rw [mul_smul, h6, inv_smul_smul])) (Prod.ext hya hy)
      have h8 := (hx y (Prod.ext hya hy)).mul_left h7.inv_left
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h8
      exact hyk h8.eq.symm

include hK hadj hone in
/-- **The tori of a tree**: the two sides of a torus are the edges with its group. -/
theorem isSeparated {e : X →* permLimit Z} (he : Injective e)
    (hS : ∀ (x : X), ∀ v ∈ E.inner ∪ E.outer, x • v ∈ E.inner ∪ E.outer)
    (hsep : ∀ v ∈ E.inner ∪ E.outer, SeparatesEdges e E.tree v) : E.IsSeparated e where
  injective := he
  smul x hd := ⟨hT.smul_adj x hd.1, hS x _ hd.2⟩
  smul_ne_swap x hd h := hT.smul_ne x hd.1 (congrArg Prod.fst h) (congrArg Prod.snd h)
  exists_opposite hd := hT.exists_isOpposite hK hadj hd
  exists_smul_eq := fun {d d'} hd h => by
    have h1 := (hd.swap_or.resolve_left fun h1 => hd.adj_left.ne (by rw [h, h1]; rfl)).2
    obtain ⟨k, hk, -, hall, -⟩ := (hK _ h1).exists_exchange hT.smul_adj hd.adj_left.symm
    exact ⟨k, Prod.ext ((hall d'.1 (h ▸ hd.adj_right.symm)).resolve_left hd.ne.symm).symm
      (hk.trans h)⟩
  stabilizer_eq hd := hT.stabilizer_eq_of_isOpposite hK hd
  eq_or_eq hd hf h := hT.eq_or_eq_of_stabilizer_eq hK hone hd hf h
  commute hd hx hy := hT.commute_of_smul_eq hd.1 hx hy
  smul_eq {_ x} hd hx := hT.smul_eq_of_forall_commute hK hadj hone hd hx
    ⟨hT.smul_adj x hd.1, hS x _ hd.2⟩
  eq_of_not_commute := hT.eq_of_not_commute
  separates := hsep _

end IsTorusTree

end UniversalPairing
