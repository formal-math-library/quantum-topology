import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.Curve.DiagonalCharts
import Canon.Lemmas.LanglandsStatement.Torus.GraphFrames
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.Operations

/-!
# Prime equations of graphs

Let `X` be a separated smooth curve over a field and let `ξ : T ⟶ X` be a map from an integral
scheme whose graph is not all of `X × T`.  Near each of its points the graph has an equation which
is prime in the local ring: modulo the inverse image of an equation of the diagonal the two maps
to `X` agree, so the quotient of the local ring is that of `T`.  On the slice over a rational point
of `T` the equation is a uniformiser.

## Main results

* `LanglandsSatake.mem_offGraph`: the complement of a graph.
* `LanglandsSatake.exists_prime_graph_equation`: the equation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld

namespace LanglandsSatake

/-- Equal morphisms have equal comorphisms. -/
theorem appLE_congr_hom {S Y : Scheme.{u}} {f g : S ⟶ Y} (h : f = g) {U : Y.Opens} {V : S.Opens}
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

/-- The comorphism on sections of a map out of a ring under a local ring. -/
theorem appLE_specMap_fromSpecStalk {Y : Scheme.{u}} {y : Y} {R : CommRingCat.{u}}
    (ψ : Y.presheaf.stalk y ⟶ R) {V : Y.Opens} (hy : y ∈ V)
    (e : ⊤ ≤ (Spec.map ψ ≫ Y.fromSpecStalk y) ⁻¹ᵁ V) :
    (Spec.map ψ ≫ Y.fromSpecStalk y).appLE V ⊤ e =
      Y.presheaf.germ V y hy ≫ ψ ≫ (Scheme.ΓSpecIso R).inv := by
  rw [Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app hy]
  simp only [Category.assoc]
  erw [Scheme.Hom.map_appLE]
  refine congrArg _ ((Scheme.ΓSpecIso_inv_naturality ψ).trans ?_).symm
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- Every open containing a point contains the image of a map out of its local ring. -/
theorem top_le_preimage_specMap_fromSpecStalk {Y : Scheme.{u}} {y : Y} {R : CommRingCat.{u}}
    (ψ : Y.presheaf.stalk y ⟶ R) {V : Y.Opens} (hy : y ∈ V) :
    ⊤ ≤ (Spec.map ψ ≫ Y.fromSpecStalk y) ⁻¹ᵁ V := fun r _ => by
  have h : (Y.fromSpecStalk y) ((Spec.map ψ) r) ∈ Set.range (Y.fromSpecStalk y) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h
  exact (show (Y.fromSpecStalk y) ((Spec.map ψ) r) ⤳ y from h).mem_open V.2 hy

/-- Maps out of an affine scheme into an affine open are determined by their sections. -/
theorem hom_ext_of_appLE {S : CommRingCat.{u}} {Y : Scheme.{u}} {a b : Spec S ⟶ Y} {O : Y.Opens}
    (hO : IsAffineOpen O) (ea : ⊤ ≤ a ⁻¹ᵁ O) (eb : ⊤ ≤ b ⁻¹ᵁ O)
    (h : a.appLE O ⊤ ea = b.appLE O ⊤ eb) : a = b := by
  have ha := hO.SpecMap_appLE_fromSpec a (isAffineOpen_top (Spec S)) ea
  have hb := hO.SpecMap_appLE_fromSpec b (isAffineOpen_top (Spec S)) eb
  rw [h] at ha
  rw [IsAffineOpen.fromSpec_top] at ha hb
  exact (cancel_epi (Spec S).isoSpec.inv).1 (ha.symm.trans hb)

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))}

/-- The difference of inverse images along a map to the square. -/
theorem appLE_twoPointDiff {S : Scheme.{u}} (h : S ⟶ (X ⊗ X).left) {O : X.left.Opens}
    {V : S.Opens} (e : V ≤ h ⁻¹ᵁ bothPreimage O) (g : Γ(X.left, O)) :
    h.appLE _ V e (twoPointDiff g) =
      (h ≫ (fst X X).left).appLE O V (fun _ hr => (e hr).1) g -
        (h ≫ (snd X X).left).appLE O V (fun _ hr => (e hr).2) g := by
  rw [twoPointDiff, map_sub]
  simp only [← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE]

variable [IsSeparated X.hom]

/-- The complement of the graph of a map to `X`. -/
abbrev offGraph (ξ : T ⟶ X) : (X ⊗ T).left.Opens :=
  (X ◁ ξ).left ⁻¹ᵁ diagonalComplement X

/-- A point is off the graph when it is not in the image of the graph. -/
theorem mem_offGraph (ξ : T ⟶ X) (y : (X ⊗ T).left) :
    y ∈ offGraph ξ ↔ y ∉ Set.range (graph ξ).left := by
  let x : T ⟶ power X PUnit.{u + 1} := tuple fun _ => ξ
  have hx : coord x PUnit.unit = ξ := coord_tuple _ _
  constructor
  · intro hy
    have hy' : y ∈ offGraphs x :=
      (mem_offGraphs_iff_forall x y).2 fun _ => by rw [coord_tuple]; exact hy
    have h := mem_offGraphs.1 hy' PUnit.unit
    rwa [hx] at h
  · intro hy
    have hy' : y ∈ offGraphs x := mem_offGraphs.2 fun _ => by rw [coord_tuple]; exact hy
    have h := (mem_offGraphs_iff_forall x y).1 hy' PUnit.unit
    rwa [hx] at h

omit [IsSeparated X.hom] in
/-- The inverse image of the diagonal equation vanishes on the graph. -/
theorem graph_appLE_twoPointDiff (ξ : T ⟶ X) {U : X.left.Opens} (x : Γ(X.left, U))
    {V : (X ⊗ T).left.Opens} (e : V ≤ (X ◁ ξ).left ⁻¹ᵁ bothPreimage U) :
    (graph ξ).left.app V ((X ◁ ξ).left.appLE _ V e (twoPointDiff x)) = 0 := by
  have h₁ : ((graph ξ).left ≫ (X ◁ ξ).left) ≫ (fst X X).left = ξ.left :=
    congrArg CommaMorphism.left
      (show (graph ξ ≫ X ◁ ξ) ≫ fst X X = ξ by simp [graph])
  have h₂ : ((graph ξ).left ≫ (X ◁ ξ).left) ≫ (snd X X).left = ξ.left :=
    congrArg CommaMorphism.left
      (show (graph ξ ≫ X ◁ ξ) ≫ snd X X = ξ by simp [graph])
  rw [Scheme.Hom.app_eq_appLE, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
    appLE_twoPointDiff]
  exact sub_eq_zero.2 (((ConcreteCategory.congr_hom (appLE_congr_hom h₁ _) x)).trans
    (ConcreteCategory.congr_hom (appLE_congr_hom h₂ _) x).symm)

omit [IsSeparated X.hom] in
/-- **Modulo an equation which divides the inverse images of all differences**, the functions
vanishing on the graph vanish. -/
theorem germ_mem_span_of_graph_app_eq_zero (ξ : T ⟶ X) (y : (X ⊗ T).left)
    (τ : (X ⊗ T).left.presheaf.stalk y)
    (hτ : ∀ {O : X.left.Opens} (g : Γ(X.left, O)) (hy : (X ◁ ξ).left y ∈ bothPreimage O),
      τ ∣ (X ◁ ξ).left.stalkMap y ((X ⊗ X).left.presheaf.germ _ _ hy (twoPointDiff g)))
    (hgraph : y ∈ Set.range (graph ξ).left) {V : (X ⊗ T).left.Opens} (hy : y ∈ V)
    (a : Γ((X ⊗ T).left, V)) (ha : (graph ξ).left.app V a = 0) :
    (X ⊗ T).left.presheaf.germ V y hy a ∈ Ideal.span {τ} := by
  let I : Ideal ((X ⊗ T).left.presheaf.stalk y) := Ideal.span {τ}
  let R : CommRingCat.{u} := CommRingCat.of ((X ⊗ T).left.presheaf.stalk y ⧸ I)
  let ψ : (X ⊗ T).left.presheaf.stalk y ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let j : Spec R ⟶ (X ⊗ T).left := Spec.map ψ ≫ (X ⊗ T).left.fromSpecStalk y
  let J : Over.mk (j ≫ (X ⊗ T).hom) ⟶ X ⊗ T := Over.homMk j
  have hJ : J = J ≫ snd X T ≫ graph ξ := by
    apply CartesianMonoidalCategory.hom_ext
    · have hφfst : (X ◁ ξ).left ≫ (fst X X).left = (fst X T).left :=
        congrArg CommaMorphism.left (show X ◁ ξ ≫ fst X X = fst X T by simp)
      have hφsnd : (X ◁ ξ).left ≫ (snd X X).left = (snd X T ≫ ξ).left :=
        congrArg CommaMorphism.left (show X ◁ ξ ≫ snd X X = snd X T ≫ ξ by simp)
      obtain ⟨t, ht⟩ := hgraph
      have hq : (fst X T).left y = (snd X T ≫ ξ).left y := by
        rw [← ht]
        exact (congrArg (fun f : T ⟶ X => f.left t) (show graph ξ ≫ fst X T = ξ by simp [graph])).trans
          (congrArg (fun f : T ⟶ X => f.left t)
            (show graph ξ ≫ snd X T ≫ ξ = ξ by simp [graph])).symm
      obtain ⟨_, ⟨O, hO, rfl⟩, hqO, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fst X T).left y)) isOpen_univ
      have hyO : (X ◁ ξ).left y ∈ bothPreimage O :=
        ⟨show ((X ◁ ξ).left ≫ (fst X X).left) y ∈ O by rw [hφfst]; exact hqO,
          show ((X ◁ ξ).left ≫ (snd X X).left) y ∈ O by rw [hφsnd, ← hq]; exact hqO⟩
      have e₀ : ⊤ ≤ (j ≫ (X ◁ ξ).left) ⁻¹ᵁ bothPreimage O :=
        top_le_preimage_specMap_fromSpecStalk ψ
          (V := (X ◁ ξ).left ⁻¹ᵁ bothPreimage O) hyO
      have h0 : ∀ g : Γ(X.left, O),
          (j ≫ (X ◁ ξ).left).appLE _ ⊤ e₀ (twoPointDiff g) = 0 := fun g => by
        rw [Scheme.Hom.comp_appLE, CategoryTheory.comp_apply]
        refine (ConcreteCategory.congr_hom (appLE_specMap_fromSpecStalk ψ
          (V := (X ◁ ξ).left ⁻¹ᵁ bothPreimage O) hyO _) _).trans ?_
        refine (congrArg (Scheme.ΓSpecIso R).inv.hom
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_))).trans (map_zero _)
        exact Scheme.Hom.germ_stalkMap_apply (X ◁ ξ).left _ y hyO _ ▸ hτ g hyO
      have h₁ : (j ≫ (X ◁ ξ).left) ≫ (fst X X).left = j ≫ (fst X T).left :=
        (Category.assoc _ _ _).trans (congrArg (j ≫ ·) hφfst)
      have h₂ : (j ≫ (X ◁ ξ).left) ≫ (snd X X).left = j ≫ (snd X T ≫ ξ).left :=
        (Category.assoc _ _ _).trans (congrArg (j ≫ ·) hφsnd)
      have e₁ : ⊤ ≤ (j ≫ (fst X T).left) ⁻¹ᵁ O := h₁ ▸ fun r hr => (e₀ hr).1
      have e₂ : ⊤ ≤ (j ≫ (snd X T ≫ ξ).left) ⁻¹ᵁ O := h₂ ▸ fun r hr => (e₀ hr).2
      have hmor : j ≫ (fst X T).left = j ≫ (snd X T ≫ ξ).left := by
        refine hom_ext_of_appLE hO e₁ e₂ (CommRingCat.hom_ext (RingHom.ext fun g => ?_))
        have := h0 g
        rw [appLE_twoPointDiff, sub_eq_zero] at this
        exact (((ConcreteCategory.congr_hom (appLE_congr_hom h₁ _) g)).symm.trans this).trans
          (ConcreteCategory.congr_hom (appLE_congr_hom h₂ _) g)
      have hG : (snd X T ≫ graph ξ) ≫ fst X T = snd X T ≫ ξ := by simp [graph]
      refine Over.OverMorphism.ext ?_
      refine hmor.trans (congrArg CommaMorphism.left ?_ : (J ≫ snd X T ≫ ξ).left = _)
      exact (congrArg (J ≫ ·) hG).symm.trans (Category.assoc _ _ _).symm
    · simp [graph]
  have hj : j = (j ≫ (snd X T).left) ≫ (graph ξ).left :=
    (congrArg CommaMorphism.left hJ).trans (Category.assoc _ _ _).symm
  have hzero : j.appLE V ⊤ (top_le_preimage_specMap_fromSpecStalk ψ hy) a = 0 := by
    rw [appLE_congr_hom hj, Scheme.Hom.comp_appLE, CategoryTheory.comp_apply, ha, map_zero]
  rw [appLE_specMap_fromSpecStalk ψ hy, CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hzero
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1 (hzero.trans (map_zero _).symm)

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral (X ⊗ T).left] [IsIntegral T.left]

/-- **The prime equation of a graph** near one of its points, with its restrictions to the slices
over the rational points of the base. -/
theorem exists_prime_graph_equation (ξ : T ⟶ X) (hne : Nonempty (offGraph ξ))
    (y : (X ⊗ T).left) (hy : y ∈ Set.range (graph ξ).left) :
    ∃ (V : (X ⊗ T).left.Opens) (hyV : y ∈ V) (τ : Γ((X ⊗ T).left, V)),
      (∀ y' (h : y' ∈ V),
        IsUnit ((X ⊗ T).left.presheaf.germ V y' h τ) ↔ y' ∈ offGraph ξ) ∧
      Prime ((X ⊗ T).left.presheaf.germ V y hyV τ) ∧
      ∀ (z : 𝟙_ _ ⟶ T) (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
        [IsDomain (X.left.presheaf.stalk ((z ≫ ξ).left w))]
        [IsDiscreteValuationRing (X.left.presheaf.stalk ((z ≫ ξ).left w))]
        (h : (lift (𝟙 X) (toUnit X ≫ z)).left ((z ≫ ξ).left w) ∈ V),
        Irreducible (X.left.presheaf.germ ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ V)
          ((z ≫ ξ).left w) h ((lift (𝟙 X) (toUnit X ≫ z)).left.app V τ)) := by
  obtain ⟨t₀, ht₀⟩ := hy
  obtain ⟨U, hU, x, W, hW, hdiag, hoff, hdiv⟩ := exists_diagonal_equation (X := X) (ξ.left t₀)
  have hyW : (X ◁ ξ).left y ∈ W := by
    have h : graph ξ ≫ X ◁ ξ = ξ ≫ lift (𝟙 X) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [graph]
    rw [← ht₀, show (X ◁ ξ).left ((graph ξ).left t₀) = (lift (𝟙 X) (𝟙 X)).left (ξ.left t₀) from
      congrArg (fun f : T ⟶ X ⊗ X => f.left t₀) h]
    exact hdiag _ hU
  let V := (X ◁ ξ).left ⁻¹ᵁ W
  have e : V ≤ (X ◁ ξ).left ⁻¹ᵁ bothPreimage U := fun r hr => hW hr
  let τ := (X ◁ ξ).left.appLE _ V e (twoPointDiff x)
  have hgerm : ∀ y' (h : y' ∈ V), (X ⊗ T).left.presheaf.germ V y' h τ =
      (X ◁ ξ).left.stalkMap y' ((X ⊗ X).left.presheaf.germ _ _ (hW h) (twoPointDiff x)) := by
    intro y' h
    refine ((Scheme.Hom.germ_stalkMap_apply (X ◁ ξ).left _ y' (hW h) _).trans ?_).symm
    simp only [τ, Scheme.Hom.appLE, CategoryTheory.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have hvan : (graph ξ).left.app V τ = 0 := graph_appLE_twoPointDiff ξ x e
  have hnonunit : ∀ t (h : (graph ξ).left t ∈ V),
      ¬ IsUnit ((X ⊗ T).left.presheaf.germ V _ h τ) := fun t h hu => by
    have h0 := hu.map ((graph ξ).left.stalkMap t).hom
    rw [Scheme.Hom.germ_stalkMap_apply, hvan, map_zero] at h0
    exact not_isUnit_zero h0
  have hiff : ∀ y' (h : y' ∈ V),
      IsUnit ((X ⊗ T).left.presheaf.germ V y' h τ) ↔ y' ∈ offGraph ξ := by
    intro y' h
    refine ⟨fun hu => ?_, fun hy' => ?_⟩
    · by_contra hy'
      obtain ⟨t, rfl⟩ : y' ∈ Set.range (graph ξ).left :=
        not_not.1 ((mem_offGraph ξ y').not.1 hy')
      exact hnonunit t h hu
    · rw [hgerm]
      exact (hoff _ h hy').map _
  have hyV : y ∈ V := hyW
  refine ⟨V, hyV, τ, hiff, ?_, ?_⟩
  · subst ht₀
    have hker : Ideal.span {(X ⊗ T).left.presheaf.germ V _ hyV τ} =
        RingHom.ker ((graph ξ).left.stalkMap t₀).hom := by
      refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 ?_) fun s hs => ?_
      · rw [RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply, hvan, map_zero]
      · obtain ⟨V', hyV', a, rfl⟩ := (X ⊗ T).left.presheaf.exists_germ_eq s
        rw [RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply] at hs
        have hV' : Nonempty ((graph ξ).left ⁻¹ᵁ V') := ⟨⟨t₀, hyV'⟩⟩
        refine germ_mem_span_of_graph_app_eq_zero ξ _ _ (fun g hy' => ?_) ⟨t₀, rfl⟩ hyV' a
          (germ_injective_of_isIntegral T.left t₀ hyV' (hs.trans (map_zero _).symm))
        rw [hgerm]
        exact map_dvd ((X ◁ ξ).left.stalkMap _).hom (hdiv _ hyW g hy')
    have hne0 : (X ⊗ T).left.presheaf.germ V _ hyV τ ≠ 0 := by
      intro h0
      have hτ : τ = 0 :=
        germ_injective_of_isIntegral (X ⊗ T).left _ hyV (h0.trans (map_zero _).symm)
      obtain ⟨r, hr, hr'⟩ := nonempty_preirreducible_inter V.2 (offGraph ξ).2 ⟨_, hyV⟩
        ⟨hne.some.1, hne.some.2⟩
      have hu := (hiff r hr).2 hr'
      rw [hτ, map_zero] at hu
      exact not_isUnit_zero hu
    rw [← Ideal.span_singleton_prime hne0, hker]
    exact RingHom.ker_isPrime _
  · intro z w _ _ h
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
      (X.left.presheaf.stalk ((z ≫ ξ).left w))
    have hcomp : lift (𝟙 X) (toUnit X ≫ z) ≫ X ◁ ξ = slice (z ≫ ξ) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [slice]
    have hh : (slice (z ≫ ξ)).left ((z ≫ ξ).left w) ∈ W := by
      rw [← hcomp]
      exact h
    refine (associated_stalkMap_twoPointDiff (z ≫ ξ) w x (hW hh)
      (fun g hyO => hdiv _ hh g hyO) hϖ).symm.irreducible hϖ |> fun hi => ?_
    have key : ∀ f : X ⟶ X ⊗ X, lift (𝟙 X) (toUnit X ≫ z) ≫ X ◁ ξ = f →
        ∀ hf : f.left ((z ≫ ξ).left w) ∈ bothPreimage U,
        f.left.stalkMap _ ((X ⊗ X).left.presheaf.germ _ _ hf (twoPointDiff x)) =
          X.left.presheaf.germ ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ V) ((z ≫ ξ).left w) h
            ((lift (𝟙 X) (toUnit X ≫ z)).left.app V τ) := by
      rintro f rfl hf
      rw [Scheme.Hom.germ_stalkMap_apply]
      simp only [τ, Scheme.Hom.app_eq_appLE, ← CategoryTheory.comp_apply,
        Scheme.Hom.appLE_comp_appLE]
      rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
      simp only [Scheme.Hom.appLE, CategoryTheory.comp_apply]
      erw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
      rfl
    exact key _ hcomp _ ▸ hi

end LanglandsSatake
