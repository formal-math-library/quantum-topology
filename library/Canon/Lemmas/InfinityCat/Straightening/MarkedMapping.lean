import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.Straightening.VerticalTransport
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Mapping complexes of maps that preserve marked edges

For a coCartesian fibration `q : Y ⟶ S`, a map `b : P ⟶ S` and a set `M` of edges of `P`, the maps
over `S` that send the marked edges to coCartesian ones and all their homotopies with coCartesian
components form a Kan complex, the largest one among the maps over `S`, and restriction along a
monomorphism is a Kan fibration.

A horn is a retract of a cylinder on it together with one end, so only the transport of homotopies
from their two ends is needed.

## Main results

* `InfinityCat.Straightening.mapMarked`: the mapping complex.
* `InfinityCat.Straightening.kanComplex_mapMarked`.
* `InfinityCat.Straightening.fibration_mapMarked_precomp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat.Straightening

variable {P P' Y S Z W : SSet.{u}} {b : P ⟶ S} {q : Y ⟶ S}

/-- A map out of a product preserves a set of marked edges of the first factor when it sends
every edge whose first component is marked or degenerate to a coCartesian edge. -/
def PreservesMarked (M : Set (P _⦋1⦌)) (q : Y ⟶ S) (Φ : P ⊗ Z ⟶ Y) : Prop :=
  ∀ e : (P ⊗ Z) _⦋1⦌, (e.1 ∈ M ∨ ∃ x, e.1 = P.σ 0 x) → IsCoCartesianEdge q (Φ.app _ e)

/-- Preserving marked edges is kept by maps of parameters. -/
theorem PreservesMarked.whiskerLeft {M : Set (P _⦋1⦌)} {Φ : P ⊗ Z ⟶ Y}
    (hΦ : PreservesMarked M q Φ) (g : W ⟶ Z) : PreservesMarked M q ((P ◁ g) ≫ Φ) :=
  fun e he => hΦ (e.1, g.app _ e.2) he

/-- Preserving marked edges is kept by maps that respect the marked edges. -/
theorem PreservesMarked.whiskerRight {M : Set (P _⦋1⦌)} {Φ : P ⊗ Z ⟶ Y}
    (hΦ : PreservesMarked M q Φ) (i : P' ⟶ P) {M' : Set (P' _⦋1⦌)}
    (hi : ∀ e ∈ M', i.app _ e ∈ M) : PreservesMarked M' q ((i ▷ Z) ≫ Φ) := fun e he =>
  hΦ (i.app _ e.1, e.2) (he.imp (hi _) fun ⟨x, hx⟩ =>
    ⟨i.app _ x, by rw [hx, σ_naturality_apply]⟩)

/-- The maps over the base that preserve the marked edges, with the homotopies between them that
have coCartesian components. -/
def mapMarked (b : P ⟶ S) (M : Set (P _⦋1⦌)) (q : Y ⟶ S) : (mapOver b q).Subcomplex where
  obj _ := {h | PreservesMarked M q h.1}
  map f _ hh := PreservesMarked.whiskerLeft hh (stdSimplex.map f.unop)

/-- A map to the maps over the base lands among those that preserve the marked edges exactly
when its evaluation does. -/
theorem range_le_mapMarked_iff (M : Set (P _⦋1⦌)) (z : Z ⟶ mapOver b q) :
    Subcomplex.range z ≤ mapMarked b M q ↔
      PreservesMarked M q ((P ◁ z) ≫ mapOver.ev b q) := by
  constructor
  · intro h e he
    have h' : PreservesMarked M q (z.app _ e.2).1 := h _ ⟨e.2, rfl⟩
    exact h' (e.1, stdSimplex.objEquiv.symm (𝟙 _)) he
  · rintro h Δ _ ⟨w, rfl⟩
    change PreservesMarked M q _
    rw [← mapOver.whiskerLeft_yonedaEquiv_symm_ev b q (z.app Δ w), ← SSet.yonedaEquiv_symm_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact h.whiskerLeft _

variable (b) (q) in
/-- The map to the mapping complex given by a map over the base that preserves the marked
edges. -/
noncomputable def mapMarked.curry (M : Set (P _⦋1⦌)) (Φ : P ⊗ Z ⟶ Y) (hΦ : Φ ≫ q = fst P Z ≫ b)
    (hM : PreservesMarked M q Φ) : Z ⟶ (mapMarked b M q : SSet.{u}) :=
  Subcomplex.lift (mapOver.curry b q Φ hΦ) ((range_le_mapMarked_iff M _).2
    (by rwa [mapOver.whiskerLeft_curry_ev]))

variable (b) (q) in
/-- Evaluation out of the mapping complex. -/
noncomputable def mapMarked.ev (M : Set (P _⦋1⦌)) : P ⊗ (mapMarked b M q : SSet.{u}) ⟶ Y :=
  (P ◁ (mapMarked b M q).ι) ≫ mapOver.ev b q

/-- Evaluation lies over the base. -/
theorem mapMarked.ev_comp (M : Set (P _⦋1⦌)) : mapMarked.ev b q M ≫ q = fst _ _ ≫ b := by
  rw [mapMarked.ev, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]

/-- Evaluation preserves the marked edges. -/
theorem mapMarked.ev_preserves (M : Set (P _⦋1⦌)) :
    PreservesMarked M q (mapMarked.ev b q M) :=
  (range_le_mapMarked_iff M _).1 fun Δ => by rintro _ ⟨z, rfl⟩; exact z.2

/-- Maps to the mapping complex are determined by evaluation. -/
theorem mapMarked.hom_ext {M : Set (P _⦋1⦌)} {z z' : Z ⟶ (mapMarked b M q : SSet.{u})}
    (h : (P ◁ z) ≫ mapMarked.ev b q M = (P ◁ z') ≫ mapMarked.ev b q M) : z = z' := by
  rw [← cancel_mono (mapMarked b M q).ι]
  apply mapOver.hom_ext
  simpa only [mapMarked.ev, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h

/-- Evaluating a curried map gives it back. -/
@[simp]
theorem mapMarked.whiskerLeft_curry_ev (M : Set (P _⦋1⦌)) (Φ : P ⊗ Z ⟶ Y)
    (hΦ : Φ ≫ q = fst P Z ≫ b) (hM : PreservesMarked M q Φ) :
    (P ◁ mapMarked.curry b q M Φ hΦ hM) ≫ mapMarked.ev b q M = Φ := by
  rw [mapMarked.curry, mapMarked.ev, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Subcomplex.lift_ι, mapOver.whiskerLeft_curry_ev]

variable (q) in
/-- Restriction along a map that respects the marked edges. -/
noncomputable def mapMarked.precomp (i : P' ⟶ P) {b' : P' ⟶ S} (hb : i ≫ b = b')
    {M : Set (P _⦋1⦌)} {M' : Set (P' _⦋1⦌)} (hi : ∀ e ∈ M', i.app _ e ∈ M) :
    (mapMarked b M q : SSet.{u}) ⟶ mapMarked b' M' q :=
  mapMarked.curry b' q M' ((i ▷ _) ≫ mapMarked.ev b q M)
    (by rw [Category.assoc, mapMarked.ev_comp, whiskerRight_fst_assoc, hb])
    ((mapMarked.ev_preserves M).whiskerRight i hi)

/-! ### Horns -/

/-- A horn is a retract of the cylinder on it together with one of its ends: there is a map
`Δ[1] ⊗ Δ[n + 1] ⟶ Δ[n + 1]` that is the identity at one end, takes values in the horn at the
other end and takes the cylinder of the horn to the horn. -/
theorem exists_horn_contraction (n : ℕ) (k : Fin (n + 2)) :
    ∃ (r : Δ[1] ⊗ Δ[n + 1] ⟶ (Δ[n + 1] : SSet.{u})) (ε ε' : Fin 2),
      ε ≠ ε' ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm ε')) (𝟙 _) ≫ r = 𝟙 _ ∧
      Subcomplex.range (lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ r) ≤ Λ[n + 1, k] ∧
      Subcomplex.range (Δ[1] ◁ Λ[n + 1, k].ι ≫ r) ≤ Λ[n + 1, k] := by
  -- the map of vertices: at the end `ε` one vertex next to `k` is sent to `k`
  have key : ∀ (ε ε' : Fin 2) (j : Fin (n + 2)), j ≠ k → ε ≠ ε' →
      Monotone (fun z : Fin 2 × Fin (n + 2) => if z.1 = ε ∧ z.2 = j then k else z.2) →
      ∃ (r : Δ[1] ⊗ Δ[n + 1] ⟶ (Δ[n + 1] : SSet.{u})) (ε ε' : Fin 2), ε ≠ ε' ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm ε')) (𝟙 _) ≫ r = 𝟙 _ ∧
        Subcomplex.range (lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ r) ≤
          Λ[n + 1, k] ∧
        Subcomplex.range (Δ[1] ◁ Λ[n + 1, k].ι ≫ r) ≤ Λ[n + 1, k] := by
    intro ε ε' j hj hε hmono
    refine ⟨mapOfPair (a := 1) (b := n + 1) (c := n + 1) ⟨_, hmono⟩, ε, ε', hε, ?_, ?_, ?_⟩
    · ext Δ x
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => ?_)))
      change (if ε' = ε ∧ stdSimplex.asOrderHom x i = j then k else stdSimplex.asOrderHom x i) =
        stdSimplex.asOrderHom x i
      rw [if_neg fun h => hε h.1.symm]
    · rintro Δ _ ⟨x, rfl⟩
      rw [mem_horn_iff]
      intro h
      have hmem : j ∈ Set.univ := Set.mem_univ j
      rw [← h] at hmem
      obtain ⟨i, hi⟩ | hk := hmem
      · change (if ε = ε ∧ stdSimplex.asOrderHom x i = j then k else
          stdSimplex.asOrderHom x i) = j at hi
        split_ifs at hi with hc
        · exact hj hi.symm
        · exact hc ⟨rfl, hi⟩
      · exact hj hk
    · rintro Δ _ ⟨⟨t, x, hx⟩, rfl⟩
      rw [mem_horn_iff] at hx ⊢
      obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 hx
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hv
      intro h
      have hmem : v ∈ Set.univ := Set.mem_univ v
      rw [← h] at hmem
      obtain ⟨i, hi⟩ | hk := hmem
      · change (if stdSimplex.asOrderHom t i = ε ∧ stdSimplex.asOrderHom x i = j then k else
          stdSimplex.asOrderHom x i) = v at hi
        split_ifs at hi with hc
        · exact hv.2 hi.symm
        · exact hv.1 i hi
      · exact hv.2 hk
  by_cases hk : k = Fin.last (n + 1)
  · subst hk
    refine key 1 0 (Fin.last n).castSucc (Fin.castSucc_ne_last _) (by decide) ?_
    rintro ⟨s, i⟩ ⟨t, l⟩ ⟨hst, hil⟩
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · obtain ⟨rfl, rfl⟩ := h₁
      have ht : t = 1 := le_antisymm (by omega) hst
      have hl : (Fin.last n).castSucc ≠ l := fun e => h₂ ⟨ht, e.symm⟩
      have : (Fin.last n).castSucc < l := lt_of_le_of_ne hil hl
      simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_last] at this ⊢
      omega
    · exact Fin.le_last _
    · exact hil
  · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk
    refine key 0 1 k'.succ (Ne.symm (Fin.castSucc_lt_succ (i := k')).ne) (by decide) ?_
    rintro ⟨s, i⟩ ⟨t, l⟩ ⟨hst, hil⟩
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · obtain ⟨rfl, rfl⟩ := h₁
      exact (Fin.castSucc_lt_succ (i := k')).le.trans hil
    · obtain ⟨rfl, rfl⟩ := h₂
      have hs : s = 0 := le_antisymm hst (Fin.zero_le _)
      have hi : i ≠ k'.succ := fun e => h₁ ⟨hs, e⟩
      have : i < k'.succ := lt_of_le_of_ne hil hi
      simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at this ⊢
      omega
    · exact hil

/-- The end `s` of a cylinder. -/
noncomputable abbrev cylinderEnd (K : SSet.{u}) (s : Fin 2) : K ⟶ Δ[1] ⊗ K :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm s)) (𝟙 K)

/-- Maps of cylinders are compatible with their ends. -/
theorem cylinderEnd_naturality {A K : SSet.{u}} (f : A ⟶ K) (s : Fin 2) :
    cylinderEnd A s ≫ Δ[1] ◁ f = f ≫ cylinderEnd K s := by
  rw [lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id]

/-- Homotopies over a constant homotopy of the base with coCartesian components, given on two
simplicial subsets, extend from either end. -/
theorem exists_vertical_extension_pair (hq : IsCoCartesianFibration q) {K K₁ K₂ : SSet.{u}}
    (f₁ : K₁ ⟶ K) (f₂ : K₂ ⟶ K) [Mono f₁] [Mono f₂] (ε : Fin 2) (a : K ⟶ Y)
    (w₁ : Δ[1] ⊗ K₁ ⟶ Y) (w₂ : Δ[1] ⊗ K₂ ⟶ Y)
    (hag : ∀ Δ (t : (Δ[1] : SSet.{u}).obj Δ) x y, f₁.app Δ x = f₂.app Δ y →
      w₁.app Δ (t, x) = w₂.app Δ (t, y))
    (h₁ : w₁ ≫ q = snd _ _ ≫ f₁ ≫ a ≫ q) (h₂ : w₂ ≫ q = snd _ _ ≫ f₂ ≫ a ≫ q)
    (e₁ : cylinderEnd K₁ ε ≫ w₁ = f₁ ≫ a) (e₂ : cylinderEnd K₂ ε ≫ w₂ = f₂ ≫ a)
    (c₁ : ∀ z, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ w₁)))
    (c₂ : ∀ z, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ w₂))) :
    ∃ H : Δ[1] ⊗ K ⟶ Y, H ≫ q = snd _ _ ≫ a ≫ q ∧ Δ[1] ◁ f₁ ≫ H = w₁ ∧ Δ[1] ◁ f₂ ≫ H = w₂ ∧
      cylinderEnd K ε ≫ H = a ∧
        ∀ z, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H)) := by
  have hag' : ∀ (Δ : SimplexCategoryᵒᵖ) (x : K₁.obj Δ) (y : K₂.obj Δ),
      f₁.app Δ x = f₂.app Δ y → (MonoidalClosed.curry w₁).app Δ x =
        (MonoidalClosed.curry w₂).app Δ y := by
    intro Δ x y hxy
    have key : Δ[1] ◁ SSet.yonedaEquiv.symm x ≫ w₁ = Δ[1] ◁ SSet.yonedaEquiv.symm y ≫ w₂ := by
      ext d ⟨t, α⟩
      refine hag d t _ _ ?_
      have h : SSet.yonedaEquiv.symm x ≫ f₁ = SSet.yonedaEquiv.symm y ≫ f₂ := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hxy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) α
    have h := congrArg MonoidalClosed.curry key
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_left,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
    exact SSet.yonedaEquiv.symm.injective h
  obtain ⟨g, hg₁, hg₂⟩ := exists_map_on_union f₁ f₂ (MonoidalClosed.curry w₁)
    (MonoidalClosed.curry w₂) hag'
  let A := Subcomplex.range f₁ ⊔ Subcomplex.range f₂
  let j₁ : K₁ ⟶ (A : SSet.{u}) := Subcomplex.lift f₁ le_sup_left
  let j₂ : K₂ ⟶ (A : SSet.{u}) := Subcomplex.lift f₂ le_sup_right
  let G := MonoidalClosed.uncurry g
  have hG₁ : Δ[1] ◁ j₁ ≫ G = w₁ := by
    rw [← MonoidalClosed.uncurry_natural_left,
      show j₁ ≫ g = MonoidalClosed.curry w₁ from by ext Δ z; exact hg₁ Δ z (Or.inl ⟨z, rfl⟩),
      MonoidalClosed.uncurry_curry]
  have hG₂ : Δ[1] ◁ j₂ ≫ G = w₂ := by
    rw [← MonoidalClosed.uncurry_natural_left,
      show j₂ ≫ g = MonoidalClosed.curry w₂ from by ext Δ z; exact hg₂ Δ z (Or.inr ⟨z, rfl⟩),
      MonoidalClosed.uncurry_curry]
  have hcases : ∀ {Δ} (z : (A : SSet.{u}).obj Δ), (∃ y, z = j₁.app Δ y) ∨ ∃ y, z = j₂.app Δ y := by
    rintro Δ ⟨z, (⟨y, rfl⟩ | ⟨y, rfl⟩)⟩
    exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨y, rfl⟩]
  -- two maps out of `A`, or out of its cylinder, are compared on the two parts
  have hext : ∀ {Q : SSet.{u}} {φ ψ : (A : SSet.{u}) ⟶ Q}, j₁ ≫ φ = j₁ ≫ ψ → j₂ ≫ φ = j₂ ≫ ψ →
      φ = ψ := by
    intro Q φ ψ k₁ k₂
    ext Δ z
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcases z
    exacts [ConcreteCategory.congr_hom (NatTrans.congr_app k₁ Δ) y,
      ConcreteCategory.congr_hom (NatTrans.congr_app k₂ Δ) y]
  have hGq : G ≫ q = snd _ _ ≫ A.ι ≫ a ≫ q := by
    ext Δ ⟨t, z⟩
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcases z
    · refine (congrArg (q.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ)
        ((t, y) : (Δ[1] ⊗ K₁).obj Δ))).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) ((t, y) : (Δ[1] ⊗ K₁).obj Δ)
    · refine (congrArg (q.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hG₂ Δ)
        ((t, y) : (Δ[1] ⊗ K₂).obj Δ))).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ Δ) ((t, y) : (Δ[1] ⊗ K₂).obj Δ)
  have hend : cylinderEnd (A : SSet.{u}) ε ≫ G = A.ι ≫ a :=
    hext (by rw [← Category.assoc, ← cylinderEnd_naturality, Category.assoc, hG₁, e₁]; rfl)
      (by rw [← Category.assoc, ← cylinderEnd_naturality, Category.assoc, hG₂, e₂]; rfl)
  have hedge : ∀ z : (A : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ G)) := by
    intro z
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcases z
    · have h := c₁ y
      rwa [← hG₁, lift_whiskerLeft_assoc, const_comp] at h
    · have h := c₂ y
      rwa [← hG₂, lift_whiskerLeft_assoc, const_comp] at h
  obtain ⟨H, hHq, hHA, hHa, hHc⟩ : ∃ H : Δ[1] ⊗ K ⟶ Y, H ≫ q = snd _ _ ≫ a ≫ q ∧
      Δ[1] ◁ A.ι ≫ H = G ∧ cylinderEnd K ε ≫ H = a ∧
        ∀ z, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H)) := by
    obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
    · exact hq.exists_transport_of_mono A.ι a (snd _ _ ≫ a ≫ q) G
        (by rw [lift_snd_assoc, Category.id_comp]) (by rw [hGq, whiskerLeft_snd_assoc]) hend hedge
    · exact exists_vertical_transport_one_of_mono hq A.ι a G hGq hend hedge
  refine ⟨H, hHq, ?_, ?_, hHa, hHc⟩
  · rw [← hG₁, ← hHA, ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.lift_ι]
  · rw [← hG₂, ← hHA, ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.lift_ι]

/-- A vertical homotopy with coCartesian components takes an edge to a coCartesian edge at one
end exactly when it does at the other. -/
theorem isCoCartesianEdge_cylinderEnd (hq : IsCoCartesianFibration q) {K : SSet.{u}}
    (H : Δ[1] ⊗ K ⟶ Y) (c : K ⟶ S) (hH : H ≫ q = snd _ _ ≫ c)
    (hc : ∀ z, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H)))
    (s s' : Fin 2) (z : K _⦋1⦌) (h : IsCoCartesianEdge q ((cylinderEnd K s ≫ H).app _ z)) :
    IsCoCartesianEdge q ((cylinderEnd K s' ≫ H).app _ z) := by
  have key := isCoCartesianEdge_iff_of_verticalHomotopy hq
    (lift (snd K Δ[1]) (fst K Δ[1]) ≫ H) c (by rw [Category.assoc, hH, lift_snd_assoc])
    (fun z => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact hc z) z
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, ι₀_snd, ι₀_fst, ι₁_snd,
    ι₁_fst] at key
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · obtain rfl | rfl : s' = 0 ∨ s' = 1 := by omega
    exacts [h, key.1 h]
  · obtain rfl | rfl : s' = 0 ∨ s' = 1 := by omega
    exacts [key.2 h, h]

/-- Maps that preserve marked edges extend along horns, relative to a monomorphism. -/
theorem exists_lift_horn (hq : IsCoCartesianFibration q) (i : P' ⟶ P) [Mono i]
    {M : Set (P _⦋1⦌)} {M' : Set (P' _⦋1⦌)} (n : ℕ) (k : Fin (n + 2))
    (u : P' ⊗ Δ[n + 1] ⟶ Y) (hu : u ≫ q = fst _ _ ≫ i ≫ b) (huM : PreservesMarked M' q u)
    (v : P ⊗ (Λ[n + 1, k] : SSet.{u}) ⟶ Y) (hv : v ≫ q = fst _ _ ≫ b)
    (hvM : PreservesMarked M q v)
    (huv : (i ▷ _) ≫ v = (P' ◁ Λ[n + 1, k].ι) ≫ u) :
    ∃ L : P ⊗ Δ[n + 1] ⟶ Y, L ≫ q = fst _ _ ≫ b ∧ PreservesMarked M q L ∧
      (i ▷ _) ≫ L = u ∧ (P ◁ Λ[n + 1, k].ι) ≫ L = v := by
  obtain ⟨r, ε, ε', -, hr₁, hr₀, hrΛ⟩ := exists_horn_contraction.{u} n k
  let Λι := (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let rε := Subcomplex.lift _ hr₀
  let rΛ := Subcomplex.lift _ hrΛ
  have hrε : ∀ Δ (d : (Δ[n + 1] : SSet.{u}).obj Δ), (rε.app Δ d).1 =
      r.app Δ ((cylinderEnd (Δ[n + 1] : SSet.{u}) ε).app Δ d) := fun _ _ => rfl
  have hrΛι : ∀ Δ (t : (Δ[1] : SSet.{u}).obj Δ) (l : (Λ[n + 1, k] : SSet.{u}).obj Δ),
      (rΛ.app Δ (t, l)).1 = r.app Δ (t, l.1) := fun _ _ _ => rfl
  have hr₁' : ∀ Δ (d : (Δ[n + 1] : SSet.{u}).obj Δ),
      r.app Δ ((cylinderEnd (Δ[n + 1] : SSet.{u}) ε').app Δ d) = d := fun Δ d =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hr₁ Δ) d
  let a : P ⊗ Δ[n + 1] ⟶ Y := (P ◁ rε) ≫ v
  have ha : a ≫ q = fst _ _ ≫ b := by rw [Category.assoc, hv, whiskerLeft_fst_assoc]
  let f₁ := i ▷ (Δ[n + 1] : SSet.{u})
  let f₂ := P ◁ Λι
  let w₁ := lift (snd _ _ ≫ fst P' Δ[n + 1]) ((Δ[1] ◁ snd P' Δ[n + 1]) ≫ r) ≫ u
  let w₂ := lift (snd _ _ ≫ fst P (Λ[n + 1, k] : SSet.{u}))
    ((Δ[1] ◁ snd P (Λ[n + 1, k] : SSet.{u})) ≫ rΛ) ≫ v
  have : Mono f₁ := (NatTrans.mono_iff_mono_app _).2 fun Δ => (mono_iff_injective _).2 fun x y h =>
    Prod.ext ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)
  have : Mono f₂ := (NatTrans.mono_iff_mono_app _).2 fun Δ => (mono_iff_injective _).2 fun x y h =>
    Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  have huv' : ∀ Δ (p : P'.obj Δ) (l : (Λ[n + 1, k] : SSet.{u}).obj Δ),
      v.app Δ (i.app Δ p, l) = u.app Δ (p, l.1) := fun Δ p l =>
    ConcreteCategory.congr_hom (NatTrans.congr_app huv Δ)
      ((p, l) : (P' ⊗ (Λ[n + 1, k] : SSet.{u})).obj Δ)
  have hσ : ∀ (Q : SSet.{u}) (p : Q _⦋0⦌), (SSet.const p : Δ[1] ⟶ Q).app _
      (SSet.yonedaEquiv (𝟙 _)) = Q.σ 0 p := fun Q p => by
    change Q.map _ p = Q.map _ p
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  obtain ⟨H, hHq, hH₁, hH₂, hHa, hHc⟩ := exists_vertical_extension_pair hq f₁ f₂ ε a w₁ w₂
    (by
      rintro Δ t ⟨p', d⟩ ⟨p, l⟩ h
      obtain rfl : i.app Δ p' = p := (congrArg Prod.fst h :)
      obtain rfl : d = l.1 := (congrArg Prod.snd h :)
      exact ((huv' Δ p' (rΛ.app Δ (t, l))).trans (congrArg (fun w => u.app Δ (p', w))
        (hrΛι Δ t l))).symm)
    (by rw [Category.assoc, hu, lift_fst_assoc, Category.assoc, ha, whiskerRight_fst_assoc])
    (by rw [Category.assoc, hv, lift_fst_assoc, Category.assoc, ha, whiskerLeft_fst_assoc])
    (by
      ext Δ ⟨p, d⟩
      exact ((huv' Δ p (rε.app Δ d)).trans (congrArg (fun w => u.app Δ (p, w))
        (hrε Δ d))).symm)
    (by
      ext Δ ⟨p, l⟩
      exact congrArg (fun w => v.app Δ (p, w)) (Subtype.ext rfl))
    (fun z => huM _ (Or.inr ⟨z.1, hσ P' z.1⟩))
    (fun z => hvM _ (Or.inr ⟨z.1, hσ P z.1⟩))
  refine ⟨cylinderEnd _ ε' ≫ H, by rw [Category.assoc, hHq, lift_snd_assoc, Category.id_comp, ha],
    fun z hz => isCoCartesianEdge_cylinderEnd hq H _ hHq hHc ε ε' z ?_, ?_, ?_⟩
  · rw [hHa]
    exact hvM (z.1, rε.app _ z.2) hz
  · rw [← Category.assoc, ← cylinderEnd_naturality, Category.assoc, hH₁]
    ext Δ ⟨p, d⟩
    exact congrArg (fun w => u.app Δ (p, w))
      (hr₁' Δ d)
  · rw [← Category.assoc, ← cylinderEnd_naturality, Category.assoc, hH₂]
    ext Δ ⟨p, l⟩
    exact congrArg (fun w => v.app Δ (p, w)) (Subtype.ext
      ((hrΛι Δ _ l).trans (hr₁' Δ l.1)))

/-! ### Kan complexes and fibrations -/

/-- **Restriction along a monomorphism is a Kan fibration** of mapping complexes. -/
theorem fibration_mapMarked_precomp (hq : IsCoCartesianFibration q) (i : P' ⟶ P) [Mono i]
    {b' : P' ⟶ S} (hb : i ≫ b = b') {M : Set (P _⦋1⦌)} {M' : Set (P' _⦋1⦌)}
    (hi : ∀ e ∈ M', i.app _ e ∈ M) : Fibration (mapMarked.precomp q i hb hi) := by
  subst hb
  rw [fibration_iff]
  intro A₀ B₀ f₀ hh
  simp only [J, MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  refine ⟨fun {top bot} sq => ?_⟩
  let u := (P' ◁ bot) ≫ mapMarked.ev (i ≫ b) q M'
  let v := (P ◁ top) ≫ mapMarked.ev b q M
  have huv : (i ▷ _) ≫ v = (P' ◁ Λ[n + 1, k].ι) ≫ u := by
    have h := congrArg (fun f => (P' ◁ f) ≫ mapMarked.ev (i ≫ b) q M') sq.w
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapMarked.precomp,
      mapMarked.whiskerLeft_curry_ev] at h
    rw [← whisker_exchange_assoc]
    exact h
  obtain ⟨L, hLq, hLM, hL₁, hL₂⟩ := exists_lift_horn hq i n k u
    (by rw [Category.assoc, mapMarked.ev_comp, whiskerLeft_fst_assoc])
    ((mapMarked.ev_preserves M').whiskerLeft bot) v
    (by rw [Category.assoc, mapMarked.ev_comp, whiskerLeft_fst_assoc])
    ((mapMarked.ev_preserves M).whiskerLeft top) huv
  refine ⟨⟨⟨mapMarked.curry b q M L hLq hLM, ?_, ?_⟩⟩⟩
  · apply mapMarked.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapMarked.whiskerLeft_curry_ev, hL₂]
  · apply mapMarked.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapMarked.precomp,
      mapMarked.whiskerLeft_curry_ev, whisker_exchange_assoc, mapMarked.whiskerLeft_curry_ev, hL₁]

/-- **The maps that preserve the marked edges form a Kan complex.** -/
theorem kanComplex_mapMarked (hq : IsCoCartesianFibration q) (M : Set (P _⦋1⦌)) :
    KanComplex (mapMarked b M q : SSet.{u}) := by
  let u₀ : ∀ Z : SSet.{u}, ((⊥ : P.Subcomplex) : SSet.{u}) ⊗ Z ⟶ Y := fun _ =>
    { app := fun Δ => ↾fun z => z.1.2.elim
      naturality := fun Δ Δ' f => by ext z; exact z.1.2.elim }
  refine ⟨((fibration_iff _).2 ?_).mem⟩
  intro A₀ B₀ f₀ hh
  simp only [J, MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  refine ⟨fun {top bot} sq => ?_⟩
  let i := (⊥ : P.Subcomplex).ι
  let u := u₀ (Δ[n + 1])
  obtain ⟨L, hLq, hLM, -, hL₂⟩ := exists_lift_horn hq i (M' := ∅) n k u
    (by ext Δ z; exact z.1.2.elim) (fun z _ => z.1.2.elim) ((P ◁ top) ≫ mapMarked.ev b q M)
    (by rw [Category.assoc, mapMarked.ev_comp, whiskerLeft_fst_assoc])
    ((mapMarked.ev_preserves M).whiskerLeft top) (by ext Δ z; exact z.1.2.elim)
  refine ⟨⟨⟨mapMarked.curry b q M L hLq hLM, ?_, Limits.terminal.hom_ext _ _⟩⟩⟩
  apply mapMarked.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapMarked.whiskerLeft_curry_ev, hL₂]

end InfinityCat.Straightening
