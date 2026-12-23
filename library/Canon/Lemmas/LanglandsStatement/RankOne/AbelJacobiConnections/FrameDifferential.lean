import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.VectorField.Displacement
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameDuality

/-!
# The differential of a map into a group scheme in the invariant frame

A basis of the cotangent space at the identity of a group scheme `G` gives an invariant frame
`Fᵢ`. For `f : X ⟶ G` and a vector field `P` on an open `U` of `X` there are unique functions
`bᵢ` on `U` with `P (f^* a) = ∑ bᵢ f^* (Fᵢ a)`: on an affine open they are the values on `P` of
the pullbacks along `f` of the invariant forms.

## Main definitions

* `ClassicalLanglands.cotangentFrame`: the frame.
* `ClassicalLanglands.affineValue`: the values on an affine open.
* `ClassicalLanglands.IsFrameDifferential`: the coefficients of a vector field.

## Main results

* `ClassicalLanglands.existsUnique_frameDifferential`: they exist uniquely.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open CartesianMonoidalCategory MonObj

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

/-- The invariant frame of a basis of the cotangent space. -/
def cotangentFrame : InvariantFrame G where
  rank := n
  tangent i := tangentOfDerivation j₀ h₀ (cotangentCoord b i)
  field i := (exists_invariantVectorField (tangentOfDerivation j₀ h₀ (cotangentCoord b i))).choose
  field_apply i :=
    (exists_invariantVectorField (tangentOfDerivation j₀ h₀ (cotangentCoord b i))).choose_spec
  bijective U := globalFrame_bijective_of_affine _ (fun _ hW => invariant_bijective_affine b j₀ h₀ _
    (fun i =>
      (exists_invariantVectorField (tangentOfDerivation j₀ h₀ (cotangentCoord b i))).choose_spec)
    hW) U

variable {X : Over (Spec (CommRingCat.of k))}

omit [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] [GrpObj G] in
/-- The pairing of vector fields with differentials commutes with restriction. -/
theorem restrictSections_liftKaehlerDifferential {V V' : X.left.Opens} (h : V' ≤ V)
    [Algebra Γ(X.left, V) Γ(X.left, V')] [IsScalarTower k Γ(X.left, V) Γ(X.left, V')]
    (halg : ∀ a, algebraMap Γ(X.left, V) Γ(X.left, V') a = restrictSections X h a)
    (P : vectorFields X V) (w : Ω[Γ(X.left, V)⁄k]) :
    restrictSections X h ((vectorFieldDerivation P).liftKaehlerDifferential w) =
      (vectorFieldDerivation (restrictVectorField h P)).liftKaehlerDifferential
        (KaehlerDifferential.map k k Γ(X.left, V) Γ(X.left, V') w) := by
  have hw : w ∈ Submodule.span Γ(X.left, V) (Set.range (KaehlerDifferential.D k Γ(X.left, V))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, halg]
    exact P.1.2.1 ⟨V, le_rfl⟩ ⟨V', h⟩ h a
  | zero => simp
  | add w w' _ _ hw hw' => rw [map_add, map_add, map_add, map_add, hw, hw']
  | smul a w _ hw =>
    rw [LinearMap.map_smul, LinearMap.map_smul,
      ← algebraMap_smul Γ(X.left, V') a (KaehlerDifferential.map k k _ _ w), LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, _root_.map_mul, hw, halg]

variable (f : X ⟶ G)

/-- The value on a vector field of an affine open of the pullback of an invariant form. -/
def affineValue {V : X.left.Opens} (hV : IsAffineOpen V) (P : vectorFields X V) (i : Fin n) :
    Γ(X.left, V) :=
  (vectorFieldDerivation P).liftKaehlerDifferential
    (cotangentPullback (R := Γ(X.left, V)) j₀ h₀ (affineChart hV ≫ f) (b i))

/-- The values commute with restriction. -/
theorem restrictSections_affineValue {V V' : X.left.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h : V' ≤ V) (P : vectorFields X V) (i : Fin n) :
    restrictSections X h (affineValue b j₀ h₀ f hV P i) =
      affineValue b j₀ h₀ f hV' (restrictVectorField h P) i := by
  let : Algebra Γ(X.left, V) Γ(X.left, V') := (restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ(X.left, V') :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X h).comp_algebraMap.symm
  let g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, V))) ⟶ G :=
    affineChart hV ≫ f
  have e : specMap (IsScalarTower.toAlgHom k Γ(X.left, V) Γ(X.left, V')) ≫ g =
      affineChart hV' ≫ f :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (specMap_restrictSections_affineChart hV hV' h))
  rw [affineValue, affineValue, ← show cotangentPullback j₀ h₀ _ = _ from
    congrArg (cotangentPullback (R := Γ(X.left, V')) j₀ h₀) e, cotangentPullback_comp,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  exact restrictSections_liftKaehlerDifferential h (fun _ => rfl) P _

/-- The chain rule on affine opens. -/
theorem vectorField_pullSection_eq_sum {W : G.left.Opens} (hW : IsAffineOpen W)
    {V : X.left.Opens} (hV : IsAffineOpen V) (h : V ≤ f.left ⁻¹ᵁ W) (P : vectorFields X V)
    (a : Γ(G.left, W)) :
    P.1.1 ⟨V, le_rfl⟩ (pullSection f h a) = ∑ i, affineValue b j₀ h₀ f hV P i *
      pullSection f h (((cotangentFrame b j₀ h₀).field i).1.1 ⟨W, le_top⟩ a) := by
  let φ := pullSectionAlgHom f h
  let : Algebra Γ(G.left, W) Γ(X.left, V) := φ.toRingHom.toAlgebra
  have : IsScalarTower k Γ(G.left, W) Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, W))) ⟶ G := affineChart hW
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hW
  have e : affineChart hV ≫ f =
      specMap (IsScalarTower.toAlgHom k Γ(G.left, W) Γ(X.left, V)) ≫ j :=
    affineChart_comp_eq f hW hV h
  have h1 := congrArg (fun w => (vectorFieldDerivation P).liftKaehlerDifferential
      (KaehlerDifferential.map k k Γ(G.left, W) Γ(X.left, V) w))
    (sum_invariantDerivation_smul_cotangentPullback b j₀ h₀ j a)
  simp only [map_sum, map_smul, KaehlerDifferential.map_D,
    Derivation.liftKaehlerDifferential_comp_D] at h1
  refine Eq.trans ?_ (h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · rfl
  rw [← algebraMap_smul Γ(X.left, V), map_smul, smul_eq_mul, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [affineValue, show cotangentPullback (R := Γ(X.left, V)) j₀ h₀ (affineChart hV ≫ f) =
      cotangentPullback j₀ h₀ _ from congrArg (cotangentPullback j₀ h₀) e, cotangentPullback_comp]
    rfl
  · exact congrArg (pullSection f h) ((cotangentFrame b j₀ h₀).field_apply i W hW a).symm

/-- The functions `c` are the coefficients of the image of `P` in the frame. -/
def IsFrameDifferential {U : X.left.Opens} (P : vectorFields X U)
    (c : Fin n → Γ(X.left, U)) : Prop :=
  ∀ (W : G.left.Opens) (V : X.left.Opens) (hVU : V ≤ U) (h : V ≤ f.left ⁻¹ᵁ W)
    (a : Γ(G.left, W)), P.1.1 ⟨V, hVU⟩ (pullSection f h a) =
      ∑ i, restrictSections X hVU (c i) *
        pullSection f h (((cotangentFrame b j₀ h₀).field i).1.1 ⟨W, le_top⟩ a)

/-- A relation between values of derivations holds on all differentials. -/
theorem sum_mul_liftKaehlerDifferential_eq_zero {R S A J : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing A] [Fintype J] (d : J → A) (φ : S →+* A) (δ : J → Derivation R S S)
    (hD : ∀ a, ∑ m, d m * φ (δ m a) = 0) (w : Ω[S⁄R]) :
    ∑ m, d m * φ ((δ m).liftKaehlerDifferential w) = 0 := by
  have hw : w ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    simpa [Derivation.liftKaehlerDifferential_comp_D] using hD a
  | zero => simp
  | add w w' _ _ hw hw' => simp [mul_add, Finset.sum_add_distrib, hw, hw']
  | smul a w _ hw =>
    simp only [map_smul, smul_eq_mul, map_mul, mul_left_comm (d _), ← Finset.mul_sum, hw,
      mul_zero]

/-- The coefficients are the values of the pullbacks of the forms on each affine open mapping
into one. -/
theorem IsFrameDifferential.eq_affineValue {U : X.left.Opens} {P : vectorFields X U}
    {c : Fin n → Γ(X.left, U)} (hc : IsFrameDifferential b j₀ h₀ f P c) {W : G.left.Opens}
    (hW : IsAffineOpen W) {V : X.left.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U)
    (h : V ≤ f.left ⁻¹ᵁ W) (i : Fin n) :
    restrictSections X hVU (c i) = affineValue b j₀ h₀ f hV (restrictVectorField hVU P) i := by
  classical
  let d : Fin n → Γ(X.left, V) := fun m => restrictSections X hVU (c m) -
    affineValue b j₀ h₀ f hV (restrictVectorField hVU P) m
  let δ := fun m => haveI := isOpenImmersion_affineChart hW
    invariantDerivation (B := Γ(G.left, W)) (affineChart hW)
      (tangentOfDerivation j₀ h₀ (cotangentCoord b m))
  have hD : ∀ a, ∑ m, d m * pullSection f h (δ m a) = 0 := fun a => by
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have e : ∀ m, δ m a = ((cotangentFrame b j₀ h₀).field m).1.1 ⟨W, le_top⟩ a := fun m =>
      ((cotangentFrame b j₀ h₀).field_apply m W hW a).symm
    simp only [e]
    exact (hc W V hVU h a).symm.trans
      (vectorField_pullSection_eq_sum b j₀ h₀ f hW hV h (restrictVectorField hVU P) a)
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, W))) ⟶ G := affineChart hW
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hW
  have h2 := sum_mul_liftKaehlerDifferential_eq_zero d (pullSection f h) δ hD
    (cotangentPullback j₀ h₀ j (b i))
  have e : ∀ m, (δ m).liftKaehlerDifferential (cotangentPullback j₀ h₀ j (b i)) =
      algebraMap k Γ(G.left, W) (b.repr (b i) m) := fun m =>
    invariantDerivation_cotangentPullback b j₀ h₀ j m (b i)
  simp only [e, b.repr_self, pullSection_algebraMap] at h2
  refine sub_eq_zero.1 (Eq.trans ?_ h2)
  simp [d, Finsupp.single_apply]

/-- **The differential in the frame**: every vector field has unique coefficients. -/
theorem existsUnique_frameDifferential {U : X.left.Opens} (P : vectorFields X U) :
    ∃! c : Fin n → Γ(X.left, U), IsFrameDifferential b j₀ h₀ f P c := by
  let I := {V : X.left.Opens //
    IsAffineOpen V ∧ V ≤ U ∧ ∃ W : G.left.Opens, IsAffineOpen W ∧ V ≤ f.left ⁻¹ᵁ W}
  have hcov : ∀ (V' : X.left.Opens), V' ≤ U → ∀ (W' : G.left.Opens), V' ≤ f.left ⁻¹ᵁ W' →
      ∀ z ∈ V', ∃ (V : I) (W : G.left.Opens), IsAffineOpen W ∧ W ≤ W' ∧
        V.1 ≤ f.left ⁻¹ᵁ W ∧ V.1 ≤ V' ∧ z ∈ V.1 := fun V' hV' W' h z hz => by
    obtain ⟨W, hW, hzW, hWW'⟩ := exists_isAffineOpen_mem_and_subset (U := W') (x := f.left z)
      (h hz)
    obtain ⟨V, hV, hzV, hVle⟩ := exists_isAffineOpen_mem_and_subset
      (U := V' ⊓ f.left ⁻¹ᵁ W) (x := z) ⟨hz, hzW⟩
    exact ⟨⟨V, hV, (hVle.trans inf_le_left).trans hV', W, hW, hVle.trans inf_le_right⟩, W, hW,
      hWW', hVle.trans inf_le_right, hVle.trans inf_le_left, hzV⟩
  have hcovU : U ≤ ⨆ V : I, V.1 := fun z hz => by
    obtain ⟨V, _, _, _, _, _, hzV⟩ := hcov U le_rfl ⊤ (fun _ _ => trivial) z hz
    exact Opens.mem_iSup.2 ⟨V, hzV⟩
  have hsep : ∀ {s t : Γ(X.left, U)}, (∀ V : I, restrictSections X V.2.2.1 s =
      restrictSections X V.2.2.1 t) → s = t := fun {s t} h =>
    TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun V : I => V.1) U
      (fun V => homOfLE V.2.2.1) hcovU s t h
  let val : ∀ (V : I), Fin n → Γ(X.left, V.1) := fun V =>
    affineValue b j₀ h₀ f V.2.1 (restrictVectorField V.2.2.1 P)
  have hglue : ∀ i, ∃ c : Γ(X.left, U), ∀ V : I,
      restrictSections X V.2.2.1 c = val V i := fun i => by
    refine (X.left.sheaf.existsUnique_gluing' (fun V : I => V.1) U (fun V => homOfLE V.2.2.1)
      hcovU (fun V => val V i) fun V V' => ?_).exists
    change restrictSections X (inf_le_left : V.1 ⊓ V'.1 ≤ V.1) _ =
      restrictSections X (inf_le_right : V.1 ⊓ V'.1 ≤ V'.1) _
    refine eq_of_forall_affine fun V'' h hV'' => ?_
    simp only [restrictSections_restrictSections, val]
    rw [restrictSections_affineValue b j₀ h₀ f V.2.1 hV'',
      restrictSections_affineValue b j₀ h₀ f V'.2.1 hV'']
    rfl
  choose c hc using hglue
  refine ⟨c, fun W' V' hV' h a => ?_, fun c' hc' => funext fun i => hsep fun V => ?_⟩
  · choose V W hW hWW' hVW hVV' hzV using fun z : V' => hcov V' hV' W' h z.1 z.2
    refine TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun z : V' => (V z).1) V'
      (fun z => homOfLE (hVV' z)) (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩) _ _
      fun z => ?_
    change restrictSections X (hVV' z) _ = restrictSections X (hVV' z) _
    have hpull : ∀ a, restrictSections X (hVV' z) (pullSection f h a) =
        pullSection f (hVW z) (restrictSections G (hWW' z) a) := fun a =>
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) a).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ (hVW z) (homOfLE (hWW' z)).op) a).symm
    rw [P.1.2.1 ⟨V', hV'⟩ ⟨(V z).1, (hVV' z).trans hV'⟩ (hVV' z), hpull, map_sum]
    refine (vectorField_pullSection_eq_sum b j₀ h₀ f (hW z) (V z).2.1 (hVW z)
      (restrictVectorField (V z).2.2.1 P) _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, restrictSections_restrictSections, hpull,
      ((cotangentFrame b j₀ h₀).field i).1.2.1 ⟨W', le_top⟩ ⟨W z, le_top⟩ (hWW' z)]
    exact congrArg (· * _) (hc i (V z)).symm
  · obtain ⟨W, hW, hVW⟩ := V.2.2.2
    exact (hc'.eq_affineValue b j₀ h₀ f hW V.2.1 V.2.2.1 hVW i).trans (hc i V).symm

end ClassicalLanglands

end
