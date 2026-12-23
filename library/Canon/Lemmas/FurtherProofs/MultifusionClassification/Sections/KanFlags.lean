import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Contractible
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FlagSpace
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The space of flags is a Kan complex

A map from a horn to the space of flags of a category `V` is a functor on the flags of faces of the
horn. If the diagrams on contractible categories have sections, such a functor extends to all flags:
to a flag outside the horn it assigns the sections over the flags of the horn that contain the faces
of this flag in the horn, and these contract.

## Main results

* `FurtherProofs.MultifusionClassification.contracts_flags`: the flags of a simplex contract.
* `FurtherProofs.MultifusionClassification.kanComplex_flagSpace`: the space of flags of a category
  with sections is a Kan complex.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherFusion SSet
open PartialOrder (NonemptyFiniteChains)

namespace FurtherProofs.MultifusionClassification

section Chains

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]

/-- Comparable monotone maps of partial orders of finite height are connected by a zigzag on the
partial orders of chains. -/
theorem zigzag_orderHomMap {ρ : X → ℕ} (hρ : StrictMono ρ) {m : ℕ} (hm : ∀ x, ρ x < m)
    {f g : X →o Y} (h : f ≤ g) : Zigzag (NonemptyFiniteChains.orderHomMap f)
      (NonemptyFiniteChains.orderHomMap g) := by
  classical
  -- the map that is `f` below a height and `g` above it
  let s (j : ℕ) : X →o Y :=
    { toFun := fun x => if ρ x < j then f x else g x
      monotone' := fun x y hxy => by
        have := hρ.monotone hxy
        dsimp only
        split_ifs
        · exact f.monotone hxy
        · exact (f.monotone hxy).trans (h y)
        · omega
        · exact g.monotone hxy }
  have hs (j x) : s (j + 1) x ≤ s j x := by
    change (if ρ x < j + 1 then f x else g x) ≤ if ρ x < j then f x else g x
    split_ifs
    · exact le_rfl
    · exact h x
    · omega
    · exact le_rfl
  have hs' (j) {x y : X} (hxy : x < y) : s j x ≤ s (j + 1) y := by
    have := hρ hxy
    change (if ρ x < j then f x else g x) ≤ if ρ y < j + 1 then f y else g y
    split_ifs
    · exact f.monotone hxy.le
    · exact (f.monotone hxy.le).trans (h y)
    · omega
    · exact g.monotone hxy.le
  let u (j : ℕ) : NonemptyFiniteChains X →o NonemptyFiniteChains Y :=
    { toFun := fun y =>
        { finset := (y.map (s j)).finset ∪ (y.map (s (j + 1))).finset
          nonempty := (y.map (s j)).nonempty.inl
          comparable := by
            have key {a b : X} (ha : a ∈ y.finset) (hb : b ∈ y.finset) :
                s j a ≤ s (j + 1) b ∨ s (j + 1) b ≤ s j a := by
              rcases y.comparable ⟨b, hb⟩ ⟨a, ha⟩ with hab | hab
              · exact .inr ((hs j b).trans ((s j).monotone hab))
              · rcases (show a ≤ b from hab).eq_or_lt with rfl | hab
                · exact .inr (hs j a)
                · exact .inl (hs' j hab)
            rintro ⟨a, ha⟩ ⟨b, hb⟩
            rcases Finset.mem_union.1 ha with ha' | ha' <;>
              rcases Finset.mem_union.1 hb with hb' | hb'
            · exact (y.map (s j)).comparable ⟨a, ha'⟩ ⟨b, hb'⟩
            · obtain ⟨a, h₁, rfl⟩ := (y.mem_map_iff _ _).1 ha'
              obtain ⟨b, h₂, rfl⟩ := (y.mem_map_iff _ _).1 hb'
              exact key h₁ h₂
            · obtain ⟨a, h₁, rfl⟩ := (y.mem_map_iff _ _).1 ha'
              obtain ⟨b, h₂, rfl⟩ := (y.mem_map_iff _ _).1 hb'
              exact (key h₂ h₁).symm
            · exact (y.map (s (j + 1))).comparable ⟨a, ha'⟩ ⟨b, hb'⟩ }
      monotone' := fun y y' hy => Finset.union_subset_union
        ((NonemptyFiniteChains.orderHomMap (s j)).monotone hy)
        ((NonemptyFiniteChains.orderHomMap (s (j + 1))).monotone hy) }
  have key (j : ℕ) : Zigzag (NonemptyFiniteChains.orderHomMap (s j))
      (NonemptyFiniteChains.orderHomMap (s 0)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine (Zigzag.of_hom_inv (j₂ := u j) (homOfLE fun y => ?_) (homOfLE fun y => ?_)).trans ih
      · exact Finset.subset_union_right
      · exact Finset.subset_union_left
  have h₀ : s 0 = g := OrderHom.ext _ _ (funext fun x =>
    (if_neg (ρ x).not_lt_zero : (if ρ x < 0 then f x else g x) = g x))
  have h₁ : s m = f := OrderHom.ext _ _ (funext fun x =>
    (if_pos (hm x) : (if ρ x < m then f x else g x) = f x))
  rw [← h₁, ← h₀]
  exact key m

/-- The chains of a partial order that contracts by monotone maps contract. -/
theorem contracts_chains {ρ : X → ℕ} (hρ : StrictMono ρ) {m : ℕ} (hm : ∀ x, ρ x < m) {f : X →o X}
    {x₀ : X} (hf : ∀ x, x ≤ f x) (hf' : ∀ x, x₀ ≤ f x) : Contracts (NonemptyFiniteChains X) := by
  have h := (zigzag_orderHomMap hρ hm (f := .id) hf).trans
    (zigzag_orderHomMap hρ hm (f := .const X x₀) hf').symm
  refine ⟨{ finset := {x₀}, comparable := fun a b => ?_ }, ?_⟩
  · exact .inl ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm).le
  · have h' := zigzag_obj_of_zigzag OrderHom.equivalenceFunctor.functor h
    convert h' using 1
    · exact Flags.functor_ext fun x => (Flags.chains_map_id x).symm
    · refine Flags.functor_ext fun x => NonemptyFiniteChains.ext (Finset.ext fun y => ?_)
      refine Finset.mem_singleton.trans ⟨?_, fun h => ?_⟩
      · rintro rfl
        exact (x.mem_map_iff _ _).2 ⟨x.nonempty.choose, x.nonempty.choose_spec, rfl⟩
      · obtain ⟨-, -, rfl⟩ := (x.mem_map_iff _ _).1 h
        rfl

/-- The number of elements of chains is strictly monotone. -/
theorem strictMono_card : StrictMono fun c : NonemptyFiniteChains X => c.finset.card :=
  fun _ _ h => Finset.card_lt_card h

end Chains

/-- The flags of a simplex contract. -/
theorem contracts_flags (n : ℕ) : Contracts (Flags n) :=
  contracts_chains strictMono_card (m := n + 2)
    (fun _ => Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin _).le))
    (f := .const _ ⟨Finset.univ, Finset.univ_nonempty, fun _ _ => le_total _ _⟩)
    (fun _ => Finset.subset_univ _) fun _ => le_rfl

section Glue

variable {Q : Type*} [Preorder Q] {V : Type*} [Category* V] {R : Q → Prop}

/-- Two functors agree below an element. -/
def AgreeBelow (T T' : Q ⥤ V) (x : Q) : Prop :=
  (Subtype.mono_coe (· ≤ x)).functor ⋙ T = (Subtype.mono_coe (· ≤ x)).functor ⋙ T'

/-- Functors that agree below each other's elements are glued. -/
theorem exists_glue (T : Subtype R → Q ⥤ V)
    (h : ∀ x y : Subtype R, x ≤ y → AgreeBelow (T x) (T y) x) :
    ∃ F : Subtype R ⥤ V, ∀ {W : Type u} [Preorder W] (g : W →o Subtype R) (T' : Q ⥤ V),
      (∀ w, AgreeBelow (T (g w)) T' (g w)) →
        g.monotone.functor ⋙ F = ((Subtype.mono_coe R).comp g.monotone).functor ⋙ T' := by
  have ho {T T' : Q ⥤ V} {x : Q} (h : AgreeBelow T T' x) : T.obj x = T'.obj x :=
    Functor.congr_obj (show _ = _ from h) ⟨x, le_rfl⟩
  have ho' {T T' : Q ⥤ V} {x y : Q} (h : AgreeBelow T T' y) (f : x ⟶ y) : T.obj x = T'.obj x :=
    Functor.congr_obj (show _ = _ from h) ⟨x, f.le⟩
  have hm {T T' : Q ⥤ V} {x y : Q} (h : AgreeBelow T T' y) (f : x ⟶ y) :
      T.map f = eqToHom (ho' h f) ≫ T'.map f ≫ eqToHom (ho h).symm :=
    Functor.congr_hom (show _ = _ from h)
      (homOfLE f.le : (⟨x, f.le⟩ : {z // z ≤ y}) ⟶ ⟨y, le_rfl⟩)
  let F : Subtype R ⥤ V :=
    { obj := fun x => (T x).obj x
      map := fun {x y} f => eqToHom (ho (h x y f.le)) ≫ (T y).map (homOfLE f.le)
      map_id := fun x => by
        rw [show (homOfLE (𝟙 x : x ⟶ x).le : (x : Q) ⟶ x) = 𝟙 _ from rfl]
        simp
      map_comp := fun {x y z} f g => by
        rw [hm (h y z g.le) (homOfLE f.le)]
        simp [← Functor.map_comp] }
  refine ⟨F, fun g T' hg => CategoryTheory.Functor.ext (fun w => ho (hg w)) fun w w' f => ?_⟩
  change eqToHom _ ≫ (T (g w')).map (homOfLE (g.monotone f.le)) = _
  rw [hm (hg w')]
  exact eqToHom_trans_assoc _ _ _

/-- A functor on a lower set with a map to a functor on the whole extends. -/
theorem exists_extension (hR : ∀ {x y}, x ≤ y → R y → R x) {F : Subtype R ⥤ V} {G : Q ⥤ V}
    (η : F ⟶ (Subtype.mono_coe R).functor ⋙ G) :
    ∃ Φ : Q ⥤ V, (Subtype.mono_coe R).functor ⋙ Φ = F := by
  classical
  let P := Subtype R ⊕ {x // ¬R x}
  let v : P → Q := Sum.elim (↑) (↑)
  let : Preorder P := Preorder.lift v
  let Ψ : P ⥤ V :=
    { obj := Sum.elim F.obj fun x => G.obj x
      map := fun {a b} f => match a, b, f with
        | .inl a, .inl b, f => F.map (homOfLE f.le : a ⟶ b)
        | .inl a, .inr b, f => η.app a ≫ G.map (homOfLE f.le : (a : Q) ⟶ b)
        | .inr a, .inl b, f => (a.2 (hR f.le b.2)).elim
        | .inr a, .inr b, f => G.map (homOfLE f.le : (a : Q) ⟶ b)
      map_id := by
        rintro (a | a)
        · exact F.map_id a
        · exact G.map_id a
      map_comp := by
        rintro (a | a) (b | b) (c | c) f g
        · exact F.map_comp (homOfLE f.le : a ⟶ b) (homOfLE g.le : b ⟶ c)
        · have h := η.naturality (homOfLE f.le : a ⟶ b)
          exact (congrArg (η.app a ≫ ·) (G.map_comp (homOfLE f.le : (a : Q) ⟶ b)
            (homOfLE g.le : (b : Q) ⟶ c))).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ G.map (homOfLE g.le : (b : Q) ⟶ c)) h.symm).trans
                (Category.assoc _ _ _)))
        · exact (b.2 (hR g.le c.2)).elim
        · exact (congrArg (η.app a ≫ ·) (G.map_comp (homOfLE f.le : (a : Q) ⟶ b)
            (homOfLE g.le : (b : Q) ⟶ c))).trans (Category.assoc _ _ _).symm
        · exact (a.2 (hR f.le b.2)).elim
        · exact (a.2 (hR f.le b.2)).elim
        · exact (b.2 (hR g.le c.2)).elim
        · exact G.map_comp (homOfLE f.le : (a : Q) ⟶ b) (homOfLE g.le : (b : Q) ⟶ c) }
  let s (x : Q) : P := if h : R x then .inl ⟨x, h⟩ else .inr ⟨x, h⟩
  have hs (x : Q) : v (s x) = x := by
    dsimp only [s]
    split_ifs <;> rfl
  have hs' : Monotone s := fun x y h => (hs x).le.trans (h.trans (hs y).ge)
  refine ⟨hs'.functor ⋙ Ψ, ?_⟩
  have h : (Subtype.mono_coe R).functor ⋙ hs'.functor =
      Monotone.functor (f := (Sum.inl : Subtype R → P)) fun _ _ h => h :=
    CategoryTheory.Functor.ext (fun x => dif_pos x.2) fun _ _ _ => Subsingleton.elim _ _
  exact congrArg (· ⋙ Ψ) h

end Glue

/-- A monotone retraction onto a set of vertices. -/
theorem exists_monotone_retraction {X : Type*} [LinearOrder X] {c : Finset X} (hc : c.Nonempty) :
    ∃ r : X →o X, (∀ v, r v ∈ c) ∧ ∀ v ∈ c, r v = v := by
  let s (v : X) : Finset X := insert (c.min' hc) (c.filter (· ≤ v))
  have hs (v) : (s v).Nonempty := Finset.insert_nonempty _ _
  refine ⟨{ toFun := fun v => (s v).max' (hs v)
            monotone' := fun v w h => Finset.max'_subset _ (Finset.insert_subset_insert _
              (Finset.monotone_filter_right _ fun _ _ h' => h'.trans h)) },
    fun v => ?_, fun v hv => ?_⟩
  · rcases Finset.mem_insert.1 ((s v).max'_mem (hs v)) with h | h
    · exact (congrArg (· ∈ c) h).mpr (c.min'_mem hc)
    · exact (Finset.mem_filter.1 h).1
  · refine le_antisymm ((s v).max'_le (hs v) _ fun w hw => ?_) ((s v).le_max' _ ?_)
    · rcases Finset.mem_insert.1 hw with rfl | h
      · exact c.min'_le v hv
      · exact (Finset.mem_filter.1 h).2
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hv, le_rfl⟩)

/-- A flag has a largest face. -/
theorem Flags.exists_max {n : ℕ} (x : Flags n) : ∃ c ∈ x.finset, ∀ d ∈ x.finset, d ≤ c := by
  obtain ⟨c, hc⟩ := x.finset.exists_maximal x.nonempty
  refine ⟨c, hc.1, fun d hd => ?_⟩
  rcases x.comparable ⟨c, hc.1⟩ ⟨d, hd⟩ with h | h
  · exact hc.2 hd h
  · exact h

/-- A flag is unchanged by a map that keeps its vertices. -/
theorem Flags.map_eq_self {n : ℕ} {f : Fin (n + 1) →o Fin (n + 1)} {x : Flags n}
    (h : ∀ c ∈ x.finset, ∀ v ∈ c.finset, f v = v) : map f x = x := by
  have key (c : NonemptyFiniteChains (Fin (n + 1))) (hc : c ∈ x.finset) : c.map f = c := by
    refine NonemptyFiniteChains.ext (Finset.ext fun v => (c.mem_map_iff _ _).trans
      ⟨?_, fun hv => ?_⟩)
    · rintro ⟨w, hw, rfl⟩
      rwa [h c hc w hw]
    · exact ⟨v, hv, h c hc v hv⟩
  refine NonemptyFiniteChains.ext (Finset.ext fun c => (x.mem_map_iff _ _).trans ⟨?_, fun hc => ?_⟩)
  · rintro ⟨d, hd, rfl⟩
    exact (congrArg (· ∈ x.finset) (key d hd)).mpr hd
  · exact ⟨c, hc, key c hc⟩

section Horn

variable {V : Type w} [Category.{v} V] {n : ℕ}

/-- The faces of a horn. -/
def IsHornFace (i : Fin (n + 2)) (c : NonemptyFiniteChains (Fin (n + 2))) : Prop :=
  ∃ j ≠ i, j ∉ c.finset

/-- The flags of faces of a horn. -/
def IsHornFlag (i : Fin (n + 2)) (x : Flags (n + 1)) : Prop :=
  ∀ c ∈ x.finset, IsHornFace i c

/-- A map from a horn to the space of flags is a functor on the flags of its faces. -/
theorem exists_hornFunctor {i : Fin (n + 2)} (t : (Λ[n + 1, i] : SSet.{max v w}) ⟶ flagSpace V) :
    ∃ F : Subtype (IsHornFlag i) ⥤ V, ∀ Φ : Flags (n + 1) ⥤ V,
      (Subtype.mono_coe (IsHornFlag i)).functor ⋙ Φ = F →
        Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm (show (flagSpace V) _⦋n + 1⦌ from Φ) = t := by
  -- the functors of the simplices of the horn
  let T {m : ℕ} (a : Fin (m + 1) →o Fin (n + 2)) (h : ∃ j ≠ i, ∀ v, a v ≠ j) : Flags m ⥤ V :=
    t.app (op ⦋m⦌) ⟨stdSimplex.objMk a, (mem_horn_iff_notMem_range _ _).2
      (h.imp fun j hj => ⟨hj.1, fun ⟨v, hv⟩ => hj.2 v hv⟩)⟩
  have hT {m m' : ℕ} {a : Fin (m + 1) →o Fin (n + 2)} (h : ∃ j ≠ i, ∀ v, a v ≠ j)
      {b : Fin (m' + 1) →o Fin (m + 1)} {c : Fin (m' + 1) →o Fin (n + 2)} (hc : a.comp b = c)
      (h' : ∃ j ≠ i, ∀ v, c v ≠ j) : T c h' = (Flags.map b).monotone.functor ⋙ T a h := by
    subst hc
    exact ConcreteCategory.congr_hom (t.naturality (SimplexCategory.mkHom b).op)
      ⟨stdSimplex.objMk a, _⟩
  have hT' {a b : Fin (n + 2) →o Fin (n + 2)} (ha : ∃ j ≠ i, ∀ v, a v ≠ j)
      (hb : ∃ j ≠ i, ∀ v, b v ≠ j) (h : b.comp a = a) {x : Flags (n + 1)}
      (hx : ∀ c ∈ x.finset, ∀ v ∈ c.finset, a v = v) : AgreeBelow (T a ha) (T b hb) x := by
    unfold AgreeBelow
    rw [hT hb h ha, ← Functor.assoc]
    exact congrArg (· ⋙ T b hb) (Flags.functor_ext fun y =>
      Flags.map_eq_self fun c hc => hx c (y.2 hc))
  choose r hr hr' using fun c : NonemptyFiniteChains (Fin (n + 2)) =>
    exists_monotone_retraction c.nonempty
  choose μ hμ hμ' using fun x : Flags (n + 1) => x.exists_max
  have hμr (x : Subtype (IsHornFlag i)) : ∃ j ≠ i, ∀ v, r (μ x) v ≠ j := by
    obtain ⟨j, hj, h⟩ := x.2 _ (hμ x)
    exact ⟨j, hj, fun v hv => h (hv ▸ hr (μ x) v)⟩
  obtain ⟨F, hF⟩ := exists_glue (fun x : Subtype (IsHornFlag i) => T (r (μ x)) (hμr x))
    fun x y hxy => hT' (hμr x) (hμr y) (OrderHom.ext _ _ (funext fun v => hr' _ _
      (hμ' y _ (hxy (hμ x)) (hr _ v)))) fun c hc v hv => hr' _ _ (hμ' x c hc hv)
  refine ⟨F, fun Φ hΦ => horn.hom_ext' fun j hj => SSet.yonedaEquiv.injective ?_⟩
  -- the face opposite to `j`
  let δ : Fin (n + 1) →o Fin (n + 2) := (SimplexCategory.δ j).toOrderHom
  have hδ v : δ v ≠ j := Fin.succAbove_ne j v
  let c : NonemptyFiniteChains (Fin (n + 2)) :=
    { finset := {j}ᶜ
      nonempty := ⟨δ 0, by simpa using hδ 0⟩
      comparable := fun a b => le_total _ _ }
  have hc v : r c v ≠ j := by simpa [c] using hr c v
  have hg (y : Flags n) : ∀ c ∈ (Flags.map δ y).finset, j ∉ c.finset := by
    intro c hc h
    obtain ⟨d, -, rfl⟩ := (y.mem_map_iff _ _).1 hc
    obtain ⟨v, -, hv⟩ := (d.mem_map_iff _ _).1 h
    exact hδ v hv
  let g : Flags n →o Subtype (IsHornFlag i) :=
    { toFun := fun y => ⟨Flags.map δ y, fun c hc => ⟨j, hj, hg y c hc⟩⟩
      monotone' := fun _ _ h => (Flags.map δ).monotone h }
  have hgc (y : Flags n) (v) : r (μ (g y)) v ∈ c.finset := Finset.mem_compl.2 fun h =>
    hg y _ (hμ (g y)) (Finset.mem_singleton.1 h ▸ hr _ v)
  have h₁ := hF g (T (r c) ⟨j, hj, hc⟩) fun y => hT' (hμr (g y)) ⟨j, hj, hc⟩
    (OrderHom.ext _ _ (funext fun v => hr' c _ (hgc y v))) fun c hc v hv =>
      hr' _ _ (hμ' _ c hc hv)
  have h₂ : (Flags.map δ).monotone.functor ⋙ Φ = T δ ⟨j, hj, hδ⟩ := by
    subst hΦ
    exact h₁.trans (hT ⟨j, hj, hc⟩ (OrderHom.ext _ _ (funext fun v => hr' c _
      (Finset.mem_compl.2 fun h => hδ v (Finset.mem_singleton.1 h)))) ⟨j, hj, hδ⟩).symm
  exact h₂

/-- The chains of faces of a horn contract. -/
theorem contracts_hornFaces (i : Fin (n + 2)) :
    Contracts (NonemptyFiniteChains (Subtype (IsHornFace i))) := by
  let f : Subtype (IsHornFace i) →o Subtype (IsHornFace i) :=
    { toFun := fun c =>
        ⟨⟨insert i c.1.finset, Finset.insert_nonempty _ _, fun _ _ => le_total _ _⟩,
          c.2.imp fun _ h => ⟨h.1, fun h' => (Finset.mem_insert.1 h').elim h.1 h.2⟩⟩
      monotone' := fun _ _ h => Finset.insert_subset_insert _ h }
  obtain ⟨j, hj⟩ := exists_ne i
  let c₀ : Subtype (IsHornFace i) :=
    ⟨⟨{i}, Finset.singleton_nonempty _, fun _ _ => le_total _ _⟩, j, hj,
      fun h => hj (Finset.mem_singleton.1 h)⟩
  exact contracts_chains (fun c d h => strictMono_card (show c.1 < d.1 from h)) (m := n + 3)
    (fun _ => Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)) (f := f)
    (x₀ := c₀) (fun _ => Finset.subset_insert _ _) fun _ =>
      Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)

/-- The flags of a horn that contain the faces of a flag in the horn. -/
abbrev HornFlagsAbove (i : Fin (n + 2)) (x : Flags (n + 1)) : Type u :=
  {y : ULift.{u} (Flags (n + 1)) // IsHornFlag i y.down ∧
    ∀ c ∈ x.finset, IsHornFace i c → c ∈ y.down.finset}

/-- The flags of a horn that contain the faces of a flag in the horn contract. -/
theorem contracts_hornFlagsAbove (i : Fin (n + 2)) (x : Flags (n + 1)) :
    Contracts (HornFlagsAbove.{u} i x) := by
  classical
  by_cases hx : ∃ c ∈ x.finset, IsHornFace i c
  · let z : Flags (n + 1) :=
      { finset := x.finset.filter (IsHornFace i)
        nonempty := hx.imp fun c hc => Finset.mem_filter.2 hc
        comparable := fun a b => x.comparable ⟨a, (Finset.mem_filter.1 a.2).1⟩
          ⟨b, (Finset.mem_filter.1 b.2).1⟩ }
    refine ⟨⟨⟨z⟩, fun c hc => (Finset.mem_filter.1 hc).2, fun c hc hc' =>
      Finset.mem_filter.2 ⟨hc, hc'⟩⟩, Zigzag.of_inv { app := fun y => homOfLE fun c hc => ?_ }⟩
    exact y.2.2 c (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2
  · let e : NonemptyFiniteChains (Subtype (IsHornFace i)) ≃o HornFlagsAbove.{u} i x :=
      { toFun := fun y => ⟨⟨y.map ⟨Subtype.val, fun _ _ h => h⟩⟩, fun c hc => by
          obtain ⟨d, -, rfl⟩ := (y.mem_map_iff _ _).1 hc
          exact d.2, fun c hc hc' => (hx ⟨c, hc, hc'⟩).elim⟩
        invFun := fun y =>
          { finset := y.1.down.finset.subtype (IsHornFace i)
            nonempty := y.1.down.nonempty.elim fun c hc =>
              ⟨⟨c, y.2.1 c hc⟩, Finset.mem_subtype.2 hc⟩
            comparable := fun a b => y.1.down.comparable ⟨a.1, Finset.mem_subtype.1 a.2⟩
              ⟨b.1, Finset.mem_subtype.1 b.2⟩ }
        left_inv := fun y => NonemptyFiniteChains.ext (Finset.ext fun c =>
          Finset.mem_subtype.trans ((y.mem_map_iff _ _).trans
            ⟨fun ⟨_, hd, h⟩ => Subtype.ext h ▸ hd, fun h => ⟨c, h, rfl⟩⟩))
        right_inv := fun y => Subtype.ext (ULift.ext _ _ (NonemptyFiniteChains.ext
          (Finset.ext fun c => (NonemptyFiniteChains.mem_map_iff _ _ _).trans
            ⟨fun ⟨_, hd, h⟩ => h ▸ Finset.mem_subtype.1 hd,
              fun h => ⟨⟨c, y.2.1 c h⟩, Finset.mem_subtype.2 h, rfl⟩⟩)))
        map_rel_iff' := by
          intro y y'
          exact Finset.image_subset_image_iff Subtype.val_injective }
    exact (contracts_hornFaces i).of_equivalence e.equivalence

/-- A functor on the flags of a horn extends to all flags, by its sections. -/
theorem exists_extension_hornFlags {θ : IdInvolution V} (S : Sections.{u} θ) {i : Fin (n + 2)}
    (F : Subtype (IsHornFlag i) ⥤ V) :
    ∃ Φ : Flags (n + 1) ⥤ V, (Subtype.mono_coe (IsHornFlag i)).functor ⋙ Φ = F := by
  have hC := contracts_hornFlagsAbove.{u} i
  let r (x : Flags (n + 1)) : HornFlagsAbove.{u} i x ⥤ Subtype (IsHornFlag i) :=
    Monotone.functor (f := fun y => ⟨y.1.down, y.2.1⟩) fun _ _ h => h
  let s {x x' : Flags (n + 1)} (h : x ≤ x') : HornFlagsAbove.{u} i x' ⥤ HornFlagsAbove.{u} i x :=
    Monotone.functor (f := fun y => ⟨y.1, y.2.1, fun c hc => y.2.2 c (h hc)⟩) fun _ _ h => h
  let e {x x' : Flags (n + 1)} (h : x ≤ x') : s h ⋙ r x ⋙ F ⟶ r x' ⋙ F := 𝟙 _
  let G : Flags (n + 1) ⥤ V :=
    { obj := fun x => S.obj (hC x) (r x ⋙ F)
      map := fun f => S.map (hC _) (hC _) (s f.le) (e f.le)
      map_id := fun x => (S.map_id (hC x) (r x ⋙ F) :)
      map_comp := fun {x y z} f g => by
        refine Eq.trans ?_ (S.map_comp (hC x) (hC y) (hC z) (s f.le) (e f.le) (s g.le)
          (e g.le)).symm
        refine congrArg (S.map (hC x) (hC z) (s (f ≫ g).le)) (NatTrans.ext (funext fun _ => ?_))
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm }
  let c (x : Subtype (IsHornFlag i)) : (Functor.const _).obj (F.obj x) ⟶ r x ⋙ F :=
    { app := fun y => F.map (homOfLE fun c hc => y.2.2 c hc (x.2 c hc) : x ⟶ (r x).obj y)
      naturality := fun y y' f => (Category.id_comp _).trans (F.map_comp _ _) }
  let η : F ⟶ (Subtype.mono_coe (IsHornFlag i)).functor ⋙ G :=
    { app := fun x => S.const (hC x) (c x)
      naturality := fun x x' f => by
        refine (S.comp_const (hC x') (F.map f) (c x')).trans (Eq.trans ?_
          (S.const_map (hC x) (hC x') (c x) (s f.le) (e f.le)).symm)
        refine congrArg (S.const (hC x')) (NatTrans.ext (funext fun y => ?_))
        exact (F.map_comp f _).symm.trans (Category.comp_id _).symm }
  exact exists_extension (fun h hy c hc => hy c (h hc)) η

end Horn

/-- The space of flags of a category with sections is a Kan complex. -/
theorem kanComplex_flagSpace {V : Type w} [Category.{v} V] {θ : IdInvolution V}
    (S : Sections.{u} θ) : SSet.KanComplex (flagSpace V) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨F, hF⟩ := exists_hornFunctor hf.desc
  obtain ⟨Φ, hΦ⟩ := exists_extension_hornFlags S F
  refine ⟨SSet.yonedaEquiv.symm (show (flagSpace V) _⦋n + 1⦌ from Φ), fun j hj => ?_⟩
  rw [← hf.ι_desc j hj, ← hF Φ hΦ, horn.ι_ι_assoc]

end FurtherProofs.MultifusionClassification
