import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval

/-!
# Shaded planar algebras by generators and relations

A shaded planar algebra with loop value `δ` is a family of spaces with an operation for every shaded
tangle, subject to `ShadedPlanar.IsPlanarAlgebra` and `ShadedPlanar.HasLoopValue`. In the other
version, `PlanarEmbedding.SliceCalculus`, only the empty diagram, the cups, the caps and the
insertions of one box into another are given, with the relations between them.

The operations of a calculus give one for every shaded tangle on the boxes with an even number of
points. Those form a planar algebra in which the tangles with one cup, one cap or one insertion act
as the given maps, and every planar algebra with a real loop value is isomorphic to such a one.
Shaded tangles do not see the boxes with an odd number of points, which a calculus may have as well.

## Main definitions

* `Published.Links.SliceCalculus.operations`: the operations of shaded tangles in a calculus.

## Main results

* `Published.Links.SliceCalculus.isPlanarAlgebra_and_hasLoopValue_iff`: planar algebras with a real
  loop value are the operations of calculi, up to isomorphism.
* `Published.Links.SliceCalculus.act_minPicture`, `Published.Links.SliceCalculus.act_maxPicture`,
  `Published.Links.SliceCalculus.act_insPicture`: the tangles with one cup, cap or insertion.
* `Published.Links.SliceCalculus.forall_act_iff`: the maps which commute with all tangles are those
  which commute with the empty diagram, cups, caps and insertions.
* `Published.Links.SliceCalculus.exists_ne_of_equiv`: calculi which differ in the boxes with an odd
  number of points may give isomorphic planar algebras.
-/

noncomputable section

universe u v

namespace Published.Links.SliceCalculus

open PlanarEmbedding ShadedPlanar

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SliceCalculus W) {s : Bool}

/-! ### Turning a box the other way -/

/-- Nested cups next to `n` points and closed with them are `n` straight strings. -/
theorem contract_ins_idn {c n r : ℕ} {y : W s} (hy : y ∈ K.gr s (c + n + r)) :
    K.contract (c + n) n (K.ins c (K.idn (PlanarEmbedding.shade s c) n) y) = y := by
  induction n generalizing r with
  | zero => exact K.unit_ins rfl (show y ∈ K.gr s (c + r) from hy) (Nat.le_add_right c r)
  | succ n ih =>
    have hy' : y ∈ K.gr s (c + n + (r + 1)) := by convert hy using 2; omega
    have hz := K.ins_mem rfl (K.idn_mem (s := PlanarEmbedding.shade s c) n) hy' (by omega)
    rw [K.idn_succ, K.ins_cup rfl (K.idn_mem n) hy' (by omega) (by omega), K.contract_succ,
      show c + (n + 1) + 1 = c + n + 2 by omega, K.contract_cup_left hz le_rfl (by omega), ih hy']
    exact K.cap_succ_cup (p := c + n) hy' (by omega)

/-- A box turned once around to the other side is the box. -/
theorem turn_left {n : ℕ} {z : W s} (hn : Even n) (hz : z ∈ K.gr s n) :
    K.contract 0 n (K.ins n z (K.idn s n)) = z := by
  have hs : s = PlanarEmbedding.shade s n := (shade_even s hn).symm
  have hs' : s = PlanarEmbedding.shade s (n + n) := (shade_even s ⟨n, rfl⟩).symm
  have hI := K.idn_mem (s := s) n
  have hV := K.ins_mem hs hI hI (Nat.le_add_left n n)
  have hX : K.ins n z (K.idn s n) ∈ K.gr s (n + (n + n)) := by
    convert K.ins_mem hs hz hI (Nat.le_add_left n n) using 2
    omega
  have hZ : K.ins (n + n) z (K.ins n (K.idn s n) (K.idn s n)) ∈
      K.gr s (n + (n + n) + (n + n)) := by
    convert K.ins_mem hs' hz hV (by omega) using 2
    omega
  have hW := contract_ins_idn K (c := n) (n := n) (r := 0) hI
  rw [← hs] at hW
  have hc := K.contract_contract (a := n) (b := n) (c := n) (q := n) hZ le_rfl le_rfl
  rw [← Nat.add_assoc, K.contract_ins_left hs' hz hV le_rfl le_rfl, hW,
    ← K.ins_zero_comm hI hz ⟨n, rfl⟩] at hc
  rw [← K.turn hn (K.contract_mem hX (Nat.zero_le n)),
    K.ins_contract hs hX hI (Nat.zero_le n) (Nat.le_add_left n n), Nat.add_zero,
    K.ins_ins hs hs hI hz hI (Nat.le_add_left n n) (Nat.le_add_left n n)]
  exact hc.symm.trans (K.idn_act (r := 0) hz)

/-! ### Planar isotopy -/

section Moves

variable {ι : Type} {X : ι → Colour} {x : ∀ i, W (X i).1}

/-- A full turn of one disc changes nothing. -/
theorem eval_turn (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {l l' : List (Slice ι)} (ht : Turn X l l') (hl : Valid X s a l b) {y : W s}
    (hy : y ∈ K.gr s a) : K.eval x l y = K.eval x l' y := by
  obtain ⟨p, i, rfl, hl'⟩ := ht
  obtain ⟨hpa, hs⟩ := hl.1
  rw [sliceShade_eq] at hs
  set n := 2 * (X i).2 with hn
  have he : Even n := even_two_mul _
  have ht : (X i).1 = PlanarEmbedding.shade (PlanarEmbedding.shade s p) n := by
    rw [shade_even _ he, hs]
  have hI := K.idn_mem (s := PlanarEmbedding.shade s p) n
  have hm : K.ins n (x i) (K.idn (PlanarEmbedding.shade s p) n) ∈
      K.gr (PlanarEmbedding.shade s p) (n + (n + n)) := by
    convert K.ins_mem ht (hx i) hI (by omega) using 2
    omega
  have key : ∀ c ≤ n, K.contract c n (K.ins n (x i) (K.idn (X i).1 n)) = x i →
      K.ins p (x i) y =
        K.eval x (mins p n ++ Slice.disc (p + n) i :: maxes (p + c) n) y := by
    intro c hc hxc
    rw [SliceCalculus.eval_append, K.eval_mins hpa hy, SliceCalculus.eval_cons, K.eval_maxes]
    show _ = K.contract (p + c) n (K.ins (p + n) (x i) (K.ins p _ y))
    rw [← K.ins_ins rfl ht hI (hx i) hy hpa (by omega), ← K.ins_contract rfl hm hy hc hpa]
    revert hm
    generalize PlanarEmbedding.shade s p = t at hs
    subst hs
    intro _
    rw [hxc]
  rcases hl' with rfl | rfl
  · exact key n le_rfl (K.turn he (hx i))
  · exact key 0 (Nat.zero_le _) (turn_left K he (hx i))

/-- An elementary move of planar isotopy does not change the value of a list of slices. -/
theorem eval_step (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {w w' : List (Slice ι)} (h : Step X w w') (hw : Valid X s a w b)
    (hw' : Valid X s a w' b) {y : W s} (hy : y ∈ K.gr s a) : K.eval x w y = K.eval x w' y := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := h
  obtain ⟨m, hw, -⟩ := valid_append_iff.mp hw
  obtain ⟨m₁, hu, hlv⟩ := valid_append_iff.mp hw
  obtain ⟨m', hw', -⟩ := valid_append_iff.mp hw'
  obtain ⟨m₂, hu', hlv'⟩ := valid_append_iff.mp hw'
  obtain rfl := valid_unique hu hu'
  simp only [SliceCalculus.eval_append]
  congr 1
  have hy' := K.eval_mem hx hu hy
  rcases hl with ⟨hz, rfl⟩ | hex | ht
  · exact K.eval_zigzag hz hlv hy'
  · refine K.eval_exchange hx hex hlv (b := m) ?_ hy'
    obtain ⟨g, k, d, rfl, rfl⟩ := hex
    obtain ⟨hg, hk, rfl⟩ := hlv
    obtain ⟨hk', hg', -⟩ := hlv'
    refine ⟨hk', hg', ?_⟩
    have h₁ := hg.inp_le
    have h₂ := hk.inp_le
    have h₃ := hk'.inp_le
    have h₄ := hg'.inp_le
    have e₁ : ∀ q, (k.setPos q).inp = k.inp := fun q => by cases k <;> rfl
    have e₂ : ∀ q, (k.setPos q).out X = k.out X := fun q => by cases k <;> rfl
    simp only [e₁, e₂, Valid] at h₂ h₃ h₄ ⊢
    omega
  · exact eval_turn K hx ht hlv hy'

end Moves

/-! ### The planar algebra of a calculus -/

/-- The operations of shaded tangles on the boxes of a calculus with an even number of points: the
slices of a tangle are drawn one after the other on the empty diagram. The laws of a planar algebra
do not involve the involution. -/
def operations : Operations fun c : Colour => K.gr c.1 (2 * c.2) where
  act {_ X Y} T x := ⟨K.eval (fun i => ((x i : K.gr (X i).1 (2 * (X i).2)) : W (X i).1)) T.word
    (K.unit Y.1), K.eval_mem (fun i => (x i).2) T.valid (K.unit_mem Y.1)⟩
  star x := x

/-- **From a calculus to a planar algebra.** The cups, caps and insertions of a calculus
`PlanarEmbedding.SliceCalculus` give a shaded planar algebra `ShadedPlanar.IsPlanarAlgebra`. -/
theorem isPlanarAlgebra_operations : IsPlanarAlgebra (operations K) where
  multilinear {ι X Y} T := by
    classical
    have key : ∀ (x : ∀ i, K.gr (X i).1 (2 * (X i).2)) (i : ι) (a : K.gr (X i).1 (2 * (X i).2)),
        (fun j => (Function.update x i a j : W (X j).1)) =
          Function.update (fun j => (x j : W (X j).1)) i a := fun x i a =>
      funext fun j => Function.apply_update (fun j => ((↑) : K.gr (X j).1 _ → W (X j).1)) x i a j
    refine ⟨MultilinearMap.mk' (fun x => (operations K).act T x) (fun x i a b => ?_)
      fun x i r a => ?_, fun _ => rfl⟩
    · refine Subtype.ext ?_
      simp only [operations, key, Submodule.coe_add]
      exact K.eval_update_add (c := fun i => (X i).1) T.nodup (T.mem i) _ _ _ _
    · refine Subtype.ext ?_
      simp only [operations, key, Submodule.coe_smul]
      exact K.eval_update_smul (c := fun i => (X i).1) T.nodup (T.mem i) _ _ _ _
  isotopic {ι X Y T T'} h x := by
    refine Subtype.ext ?_
    induction h with
    | rel T T' h => exact eval_step K (fun i => (x i).2) h T.valid T'.valid (K.unit_mem _)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  act_one x := Subtype.ext (K.ins_unit (x ()).2)
  act_relabel {ι κ X Y} T e x := by
    refine Subtype.ext ?_
    have hx : ∀ k k' : κ, k = k' →
        (⟨(X k).1, x k⟩ : Σ t, W t) = ⟨(X k').1, x k'⟩ := by
      rintro k _ rfl
      rfl
    have h := K.eval_map_shift (s := Y.1) (t := Y.1) (c' := fun i => (X (e i)).1)
      (z := fun i => (x (e i) : W (X (e i)).1)) e.symm
      (fun k => hx _ _ (e.apply_symm_apply k)) (fun k => (x k).2) (p := 0) le_rfl rfl
      (K.unit_mem _) T.valid (K.unit_mem _)
    rwa [K.ins_unit (K.unit_mem _),
      K.ins_unit (K.eval_mem (fun k => (x k).2) T.valid (K.unit_mem _))] at h
  act_glue {J I X Y Z} T S x := Subtype.ext <|
    K.eval_glueWord S (fun q => (x q : W (X q.1 q.2).1)) (fun q => (x q).2) T.valid (K.unit_mem _)

/-- The planar algebra of a calculus has the same loop value. -/
theorem hasLoopValue_operations : HasLoopValue (operations K) (K.δ : ℂ) := by
  intro ι X Y T T' u v p hT' hT x
  refine Subtype.ext ?_
  simp only [operations, Submodule.coe_smul, hT', hT]
  exact K.eval_loop (fun i => (x i).2) (hT' ▸ T'.valid) (K.unit_mem _)

/-- The empty tangle gives the empty diagram of the calculus. -/
theorem empty_operations (s : Bool) : ((operations K).empty s : W s) = K.unit s := rfl

/-- The tangle with one minimum above a disc acts as a cup of the calculus. -/
theorem act_minPicture {p k : ℕ} (hp : p ≤ 2 * k) (y : K.gr s (2 * k)) :
    ((operations K).act (minPicture s p k hp) fun _ => y : W s) = K.cup p y :=
  congrArg (K.cup p) (K.ins_unit y.2)

/-- The tangle with one maximum above a disc acts as a cap of the calculus. -/
theorem act_maxPicture {p k : ℕ} (hp : p ≤ 2 * k) (y : K.gr s (2 * (k + 1))) :
    ((operations K).act (maxPicture s p k hp) fun _ => y : W s) = K.cap p y :=
  congrArg (K.cap p) (K.ins_unit y.2)

/-- The tangle with one disc above another acts as an insertion of the calculus. -/
theorem act_insPicture {t : Bool} {p j k : ℕ} (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p)
    (x : K.gr t (2 * j)) (y : K.gr s (2 * k)) :
    ((operations K).act (insPicture hp ht rfl)
      (pairFamily (P := fun c => K.gr c.1 (2 * c.2)) (c := (t, j)) (d := (s, k)) x y) : W s) =
      K.ins p (x : W t) (y : W s) :=
  congrArg (K.ins p (x : W t)) (K.ins_unit y.2)

/-! ### The calculus of a planar algebra -/

section PlanarAlgebra

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- Operations which correspond to those of a planar algebra under isomorphisms of the spaces form a
planar algebra with the same loop value. -/
theorem isPlanarAlgebra_of_equiv {Q : Colour → Type v} [∀ c, AddCommGroup (Q c)]
    [∀ c, Module ℂ (Q c)] {O' : Operations Q} {r : ℂ} (h : IsPlanarAlgebra O')
    (hloop : HasLoopValue O' r) (e : ∀ c, P c ≃ₗ[ℂ] Q c)
    (he : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
      e Y (O.act T x) = O'.act T fun i => e (X i) (x i)) :
    IsPlanarAlgebra O ∧ HasLoopValue O r := by
  refine ⟨{
    multilinear := fun {ι X Y} T => ?_
    isotopic := fun hT x => (e _).injective (by rw [he, he, h.isotopic hT])
    act_one := fun x => (e _).injective (by rw [he, h.act_one])
    act_relabel := fun T f x => (e _).injective (by
      rw [he, he, ← h.act_relabel T f]
      rfl)
    act_glue := fun T S x => (e _).injective (by
      simp only [he]
      exact h.act_glue T S _) },
    fun T T' u v p hT' hT x => (e _).injective (by
      rw [he, map_smul, he, hloop T T' u v p hT' hT])⟩
  obtain ⟨f, hf⟩ := h.multilinear T
  exact ⟨(e Y).symm.toLinearMap.compMultilinearMap
    (f.compLinearMap fun i => (e (X i)).toLinearMap), fun x => by simp [hf, ← he]⟩

/-- **Planar algebras and calculi.** Operations of shaded tangles form a planar algebra
`ShadedPlanar.IsPlanarAlgebra` with the real loop value `δ`, `ShadedPlanar.HasLoopValue`, if and
only if they are isomorphic to the operations of a calculus `PlanarEmbedding.SliceCalculus` with
loop value `δ`. -/
theorem isPlanarAlgebra_and_hasLoopValue_iff :
    IsPlanarAlgebra O ∧ HasLoopValue O (δ : ℂ) ↔
      ∃ K : SliceCalculus (Tower P), K.δ = δ ∧ ∃ e : ∀ c, P c ≃ₗ[ℂ] K.gr c.1 (2 * c.2),
        ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
          e Y (O.act T x) = (operations K).act T fun i => e (X i) (x i) := by
  constructor
  · rintro ⟨h, hloop⟩
    let K := sliceCalculus h hloop
    refine ⟨K, rfl, fun c => LinearEquiv.ofBijective
      ((towerSingle : P c →ₗ[ℂ] Tower P c.1).codRestrict (K.gr c.1 (2 * c.2)) towerSingle_mem)
      ⟨fun a b e => towerSingle_injective (congrArg Subtype.val e), fun y => ?_⟩,
      fun {ι X Y} T x => Subtype.ext ?_⟩
    · rcases tower_cases y.2 with e | ⟨k, a, hk, e⟩
      · exact ⟨0, Subtype.ext (by simp [e])⟩
      · obtain rfl : c.2 = k := by omega
        exact ⟨a, Subtype.ext e.symm⟩
    · refine (single_act_eq_towerWord h T x).trans ?_
      show T.word.foldl (towerStep h x) (K.unit Y.1) =
        K.eval (fun i => towerSingle (x i)) T.word (K.unit Y.1)
      generalize K.unit Y.1 = y
      induction T.word generalizing y with
      | nil => rfl
      | cons g w ih =>
        rw [List.foldl_cons, ih, SliceCalculus.eval_cons]
        cases g <;> rfl
  · rintro ⟨K, rfl, e, he⟩
    exact isPlanarAlgebra_of_equiv (isPlanarAlgebra_operations K) (hasLoopValue_operations K) e he

end PlanarAlgebra

/-! ### Maps -/

section Hom

variable {W' : Bool → Type v} [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)]

/-- **Maps of planar algebras and of calculi.** Linear maps between the boxes with an even number of
points of two calculi commute with all shaded tangles if and only if they commute with the empty
diagram, the cups, the caps and the insertions. In particular the planar algebra determines these
boxes and operations of the calculus. -/
theorem forall_act_iff (K' : SliceCalculus W')
    (φ : ∀ c : Colour, K.gr c.1 (2 * c.2) →ₗ[ℂ] K'.gr c.1 (2 * c.2)) :
    (∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
        (x : ∀ i, K.gr (X i).1 (2 * (X i).2)),
        φ Y ((operations K).act T x) = (operations K').act T fun i => φ (X i) (x i)) ↔
      (∀ (s : Bool) (z : K.gr s (2 * 0)), (z : W s) = K.unit s →
        (φ (s, 0) z : W' s) = K'.unit s) ∧
      (∀ (s : Bool) (p k : ℕ) (y : K.gr s (2 * k)) (z : K.gr s (2 * (k + 1))), p ≤ 2 * k →
        (z : W s) = K.cup p (y : W s) →
          (φ (s, k + 1) z : W' s) = K'.cup p (φ (s, k) y : W' s)) ∧
      (∀ (s : Bool) (p k : ℕ) (y : K.gr s (2 * (k + 1))) (z : K.gr s (2 * k)), p ≤ 2 * k →
        (z : W s) = K.cap p (y : W s) →
          (φ (s, k) z : W' s) = K'.cap p (φ (s, k + 1) y : W' s)) ∧
      ∀ (s t : Bool) (p j k : ℕ) (x : K.gr t (2 * j)) (y : K.gr s (2 * k))
        (z : K.gr s (2 * (k + j))), t = ShadedPlanar.shade s p → p ≤ 2 * k →
        (z : W s) = K.ins p (x : W t) (y : W s) →
          (φ (s, k + j) z : W' s) = K'.ins p (φ (t, j) x : W' t) (φ (s, k) y : W' s) := by
  constructor
  · intro h
    refine ⟨fun s z hz => ?_, fun s p k y z hp hz => ?_, fun s p k y z hp hz => ?_,
      fun s t p j k x y z ht hp hz => ?_⟩
    · obtain rfl : z = (operations K).act (Picture.empty s) nofun := Subtype.ext hz
      exact congrArg Subtype.val (h (Picture.empty s) nofun)
    · obtain rfl : z = (operations K).act (minPicture s p k hp) fun _ => y :=
        Subtype.ext (hz.trans (act_minPicture K hp y).symm)
      exact (congrArg Subtype.val (h (minPicture s p k hp) fun _ => y)).trans
        (act_minPicture K' hp (φ (s, k) y))
    · obtain rfl : z = (operations K).act (maxPicture s p k hp) fun _ => y :=
        Subtype.ext (hz.trans (act_maxPicture K hp y).symm)
      exact (congrArg Subtype.val (h (maxPicture s p k hp) fun _ => y)).trans
        (act_maxPicture K' hp (φ (s, k + 1) y))
    · let v := pairFamily (P := fun c => K.gr c.1 (2 * c.2)) (c := (t, j)) (d := (s, k)) x y
      obtain rfl : z = (operations K).act (insPicture hp ht rfl) v :=
        Subtype.ext (hz.trans (act_insPicture K hp ht x y).symm)
      exact (congrArg Subtype.val (h (insPicture hp ht rfl) v)).trans
        (congrArg (K'.ins p (φ (t, j) x : W' t)) (K'.ins_unit (φ (s, k) y).2))
  · rintro ⟨hunit, hcup, hcap, hins⟩ ι X Y T x
    have key : ∀ (w : List (Slice ι)) (k n : ℕ) (y : K.gr Y.1 (2 * k)) (z : K.gr Y.1 (2 * n)),
        Valid X Y.1 (2 * k) w (2 * n) →
        (z : W Y.1) = K.eval (fun i => (x i : W (X i).1)) w (y : W Y.1) →
          (φ (Y.1, n) z : W' Y.1) =
            K'.eval (fun i => (φ (X i) (x i) : W' (X i).1)) w (φ (Y.1, k) y : W' Y.1) := by
      intro w
      induction w with
      | nil =>
        intro k n y z hv hz
        obtain rfl : k = n := Nat.eq_of_mul_eq_mul_left two_pos hv
        obtain rfl : z = y := Subtype.ext hz
        rfl
      | cons g w ih =>
        rintro k n y z ⟨hg, hv⟩ hz
        cases g with
        | min p =>
          exact (ih (k + 1) n ⟨K.cup p (y : W Y.1), K.cup_mem y.2 hg⟩ z hv hz).trans
            (congrArg _ (hcup _ p k y _ hg rfl))
        | max p =>
          change p + 2 ≤ 2 * k at hg
          obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          have hp : p ≤ 2 * k := by omega
          exact (ih k n ⟨K.cap p (y : W Y.1), K.cap_mem y.2 hp⟩ z hv hz).trans
            (congrArg _ (hcap _ p k y _ hp rfl))
        | disc p i =>
          obtain ⟨hp, ht⟩ := hg
          have hm : K.ins p (x i : W (X i).1) (y : W Y.1) ∈ K.gr Y.1 (2 * (k + (X i).2)) := by
            rw [Nat.mul_add]
            exact K.ins_mem (by rw [← sliceShade_eq, ht]) (x i).2 y.2 hp
          exact (ih (k + (X i).2) n ⟨_, hm⟩ z (by rw [Nat.mul_add]; exact hv) hz).trans
            (congrArg _ (hins _ _ p _ k (x i) y _ ht.symm hp rfl))
    exact Subtype.ext ((key T.word 0 Y.2 ⟨K.unit Y.1, K.unit_mem _⟩ _ T.valid rfl).trans
      (congrArg _ (hunit Y.1 _ rfl)))

end Hom

/-! ### Boxes with an odd number of points -/

/-- A calculus on the complex numbers in which cups and caps do nothing, insertion is multiplication
and the boxes with an odd number of points are the elements of `g`. -/
def lineCalculus (g : Ideal ℂ) : SliceCalculus fun _ => ℂ where
  gr _ m := if Even m then ⊤ else g
  unit _ := 1
  cup _ := LinearMap.id
  cap _ := LinearMap.id
  ins _ := LinearMap.mul ℂ ℂ
  δ := 1
  unit_mem _ := by simp
  cup_mem hy _ := by simpa [Nat.even_add] using hy
  cap_mem hy _ := by simpa [Nat.even_add] using hy
  ins_mem {s t p m j x y} _ hx hy _ := by
    by_cases h : Even (m + j)
    · simp [h]
    · rw [if_neg h]
      by_cases hj : Even j
      · rw [if_neg fun hm => h (hm.add hj)] at hy
        exact g.mul_mem_left x hy
      · rw [if_neg hj] at hx
        exact g.mul_mem_right y hx
  ins_unit _ := by simp
  unit_ins _ _ _ := by simp
  ins_cup _ _ _ _ _ := rfl
  ins_cap _ _ _ _ _ := rfl
  ins_ins _ _ _ _ _ _ _ := by simp; ring
  ins_comm _ _ _ _ _ _ _ _ := by simp; ring
  cap_cap _ _ _ := rfl
  cap_ins_left _ _ _ _ _ := rfl
  cap_ins_right _ _ _ _ _ := rfl
  cap_succ_cup _ _ := rfl
  cap_cup_succ _ _ := rfl
  cap_cup_self _ _ := by simp
  turn {s n x} _ _ := by
    have h₁ : ∀ (n c : ℕ) (y : ℂ),
        contractWith (W := fun _ => ℂ) (fun _ => LinearMap.id) (s := s) c n y = y := by
      intro n
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih => exact fun c y => ih (c + 1) y
    have h₂ : ∀ n : ℕ,
        nestWith (W := fun _ => ℂ) (fun _ => LinearMap.id) (fun _ => 1) s n = (1 : ℂ) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rw [h₁, h₂]
    exact mul_one x

/-- Two different calculi `PlanarEmbedding.SliceCalculus` may give isomorphic planar algebras: they
may differ in the boxes with an odd number of points. -/
theorem exists_ne_of_equiv : ∃ K K' : SliceCalculus fun _ => ℂ,
    K.gr false 1 = ⊤ ∧ K'.gr false 1 = ⊥ ∧
    ∃ φ : ∀ c : Colour, K.gr c.1 (2 * c.2) ≃ₗ[ℂ] K'.gr c.1 (2 * c.2),
      ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
        (x : ∀ i, K.gr (X i).1 (2 * (X i).2)),
        φ Y ((operations K).act T x) = (operations K').act T fun i => φ (X i) (x i) :=
  ⟨lineCalculus ⊤, lineCalculus ⊥, rfl, rfl,
    fun c => LinearEquiv.ofEq _ _ (by simp [lineCalculus]),
    (forall_act_iff (lineCalculus ⊤) (lineCalculus ⊥)
      fun c => (LinearEquiv.ofEq _ _ (by simp [lineCalculus])).toLinearMap).2
      ⟨fun _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h,
        fun _ _ _ _ _ _ _ _ _ _ h => h⟩⟩

end Published.Links.SliceCalculus
