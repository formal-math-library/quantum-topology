import Canon.Lemmas.LanglandsStatement.Semipurity.AutomorphismTransport
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.NilpotentLattice
import Canon.Lemmas.LanglandsStatement.Semipurity.OrbitBound

/-!
# Fields with stable lattices along an orbit

An action of a unipotent group on an affine open gives, near a point where it is free on tangent
vectors, independent fields with stable lattices for a module on which its fields act locally
nilpotently. An automorphism under which the module is invariant moves such data to the image of
the open, so the bound of `Semipurity.subsingleton_ext_of_fields_cover` holds along whole orbits.

## Main results

* `Semipurity.exists_hasFieldLattices_of_nilpotent`
* `Semipurity.HasFieldLattices.of_iso`, `Semipurity.HasFieldLattices.transport`
* `Semipurity.HasFieldLattices.image`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace Semipurity

section Triangular

variable {R D : Type*} [CommRing R] [Ring D] {k : Type*} [Field k] [Algebra k R] [Algebra k D]
  {ψ : R →+* D} (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c) {N : Type*} [AddCommGroup N]
  [Module D N] {s : ℕ} {ξ : Fin s → D}

include hk in
/-- A finitely generated module on which a triangular family of elements acts locally nilpotently
is a lattice module for the elements themselves. -/
theorem isLatticeModule_self [Module.Finite D N] (hnil : ∀ i, ∀ m : N, ∃ a : ℕ, ξ i ^ a • m = 0)
    (hbr : ∀ i j, i < j → ξ j * ξ i - ξ i * ξ j ∈ Submodule.span k (ξ '' Set.Ioi i)) :
    IsLatticeModule ψ ξ N := by
  classical
  refine isLatticeModule_of_nilpotent (k := k) hk ξ hnil hbr ξ (fun j i => if i = j then 1 else 0)
    fun j => ?_
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul]) (by simp),
    if_pos rfl, map_one, one_mul]

include hk in
/-- The commutators of a triangular family are combinations of it by functions. -/
theorem commutator_mem_range_combination
    (hbr : ∀ i j, i < j → ξ j * ξ i - ξ i * ξ j ∈ Submodule.span k (ξ '' Set.Ioi i)) (i j : Fin s) :
    ξ i * ξ j - ξ j * ξ i ∈ (combination ψ ξ).range := by
  have hmem : ξ i * ξ j - ξ j * ξ i ∈ Submodule.span k (Set.range ξ) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [← neg_sub (ξ j * ξ i)]
      exact neg_mem (Submodule.span_mono (Set.image_subset_range _ _) (hbr i j h))
    · rw [sub_self]; exact zero_mem _
    · exact Submodule.span_mono (Set.image_subset_range _ _) (hbr j i h)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  exact ⟨fun a => algebraMap k R (c a), by
    simp only [combination_apply, hk, smul_eq_mul, ← Algebra.smul_def, hc]⟩

end Triangular

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {d : ℕ}

/-- A finitely generated module of sections on which a triangular family of operators acts
locally nilpotently is a lattice module for them, and their commutators are combinations of them
by functions. -/
theorem isLatticeModule_operators [CharZero k] {W : X.left.Opens}
    [Module.Finite (differentialOperatorsOn X W) (sectionsModule X M W)]
    (ξ : Fin d → differentialOperatorsOn X W)
    (hnil : ∀ a, ∀ m : sectionsModule X M W, ∃ N : ℕ, ξ a ^ N • m = 0)
    (hbr : ∀ a b, a < b → ξ b * ξ a - ξ a * ξ b ∈ Submodule.span k (ξ '' Set.Ioi a)) :
    IsLatticeModule (functionOperators X W) ξ ((sectionsAt W).obj M) ∧
      ∀ a b, ξ a * ξ b - ξ b * ξ a ∈ (combination (functionOperators X W)
        fun a => (show (differentialOperatorSheaf X).obj.obj (op W) from ξ a)).range := by
  have hk : ∀ c, mulOn X W (algebraMap k Γ(X.left, W) c) =
      algebraMap k (differentialOperatorsOn X W) c := fun c =>
    functionOperators_algebraMap (U := W) c
  have h : IsLatticeModule (mulOn X W) ξ (sectionsModule X M W) :=
    isLatticeModule_self (k := k) hk hnil hbr
  exact ⟨h, commutator_mem_range_combination (ξ := ξ) (k := k) hk hbr⟩

/-- A triangular family of locally nilpotent vector fields, independent at a point, gives fields
with stable lattices near the point. -/
theorem exists_hasFieldLattices_of_nilpotent [CharZero k] [Smooth X.hom] (hM : IsCoherentDModule M)
    {W : X.left.Opens} (hW : IsAffineOpen W) (v : Fin d → vectorFields X W)
    (hnil : ∀ a, ∀ m : sectionsModule X M W, ∃ N : ℕ, (v a).1 ^ N • m = 0)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun a => (v a).1) '' Set.Ioi a))
    (f : Fin d → Γ(X.left, W)) {x : X.left}
    (hx : x ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices M d U := by
  classical
  obtain ⟨-, hfin⟩ := isCoherentDModule_iff_forall_finite.1 hM
  let g := (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det
  have := hfin W hW
  obtain ⟨hlat, hbr'⟩ := isLatticeModule_operators (fun a => (v a).1) hnil hbr
  let hgW := X.left.basicOpen_le g
  refine ⟨_, hW.basicOpen g, hx, fun a => restrictVectorField hgW (v a),
    fun b => restrictSections X hgW (f b), fun a b => bracket_mem_range_restrict hgW v (hbr' a b),
    ?_, isLatticeModule_basicOpen (isChartModule_of_isCoherentDModule W hW hM) hW hlat g rfl hgW⟩
  have hu : IsUnit (restrictSections X hgW
      (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det) :=
    X.left.toRingedSpace.isUnit_res_basicOpen g
  rw [AlgHom.map_det] at hu
  convert hu using 2
  ext a b
  exact vectorFieldDerivation_restrict hgW (v a) (f b)

/-- Fields with stable lattices pass along isomorphisms of modules. -/
theorem HasFieldLattices.of_iso [CharZero k] {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : M ≅ N) {U : X.left.Opens} (h : HasFieldLattices M d U) : HasFieldLattices N d U := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  refine ⟨v, f, hbr, hdet, ?_⟩
  let φ : (sectionsAt U).obj M ≅ (sectionsAt U).obj N := (sectionsAt U).mapIso e
  refine ⟨@Module.Finite.equiv _ _ _ _ _ _ _ _ hlat.1 φ.toLinearEquiv, fun s => ?_⟩
  classical
  obtain ⟨r, m, hs, hm⟩ := hlat.2 (s.image φ.toLinearEquiv.symm)
  have key : ∀ y ∈ (combination (functionOperators X U) m).range, φ.toLinearEquiv y ∈
      (combination (functionOperators X U) fun a => φ.toLinearEquiv (m a)).range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, by simp only [combination_apply, map_sum, map_smul]⟩
  refine ⟨r, fun a => φ.toLinearEquiv (m a), fun y hy => ?_, fun j a => ?_⟩
  · simpa using key _ (hs _ (Finset.mem_image_of_mem _ hy))
  · exact (φ.toLinearEquiv.map_smul (v j).1 (m a)) ▸ key _ (hm j a)

section Transport

variable {Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y) (U : Y.left.Opens)

/-- The image of a vector field under an isomorphism. -/
def transportVectorField (P : vectorFields X (e.hom.left ⁻¹ᵁ U)) : vectorFields Y U :=
  ⟨transportOperators e.hom (T := e.hom.left ⁻¹ᵁ U) le_rfl P.1, fun V a b => by
    refine (sectionsPullback e.hom V.1).injective ?_
    simp only [map_add, map_mul, transportOperators_apply]
    exact vectorFields_leibniz P _ _ _⟩

theorem vectorFieldDerivation_transportVectorField (P : vectorFields X (e.hom.left ⁻¹ᵁ U))
    (a : Γ(X.left, e.hom.left ⁻¹ᵁ U)) :
    vectorFieldDerivation (transportVectorField e U P) ((sectionsPullback e.hom U).symm a) =
      (sectionsPullback e.hom U).symm (vectorFieldDerivation P a) := by
  refine (sectionsPullback e.hom U).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  refine (transportOperators_apply e.hom le_rfl P.1 ⟨U, le_rfl⟩ _).trans ?_
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- Fields with stable lattices on the preimage of an open give them on the open for the module
pushed forward. -/
theorem HasFieldLattices.transport [CharZero k]
    (h : HasFieldLattices M d (e.hom.left ⁻¹ᵁ U)) :
    HasFieldLattices ((transportModules e).obj M) d U := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  let T := transportOperators e.hom (T := e.hom.left ⁻¹ᵁ U) le_rfl
  let σ := sectionsPullback e.hom U
  have hψ : ∀ a, T (mulOn X (e.hom.left ⁻¹ᵁ U) a) = mulOn Y U (σ.symm a) := fun a => by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    refine (sectionsPullback e.hom V.1).injective ?_
    refine (transportOperators_apply e.hom le_rfl _ V s).trans ?_
    change restrictSections X _ a * _ =
      sectionsPullback e.hom V.1 (restrictSections Y V.2 (σ.symm a) * s)
    rw [map_mul, sectionsPullback_restrictSections, AlgEquiv.apply_symm_apply]
  refine ⟨fun a => transportVectorField e U (v a), fun b => σ.symm (f b), fun a b => ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hbr a b
    refine ⟨fun l => σ.symm (c l), (combination_apply _ _ _).trans ?_⟩
    have h : T (∑ l, mulOn X (e.hom.left ⁻¹ᵁ U) (c l) * (v l).1) =
        T ((v a).1 * (v b).1 - (v b).1 * (v a).1) := congrArg T hc
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (h.trans ((map_sub T _ _).trans
      (congrArg₂ (· - ·) (map_mul T _ _) (map_mul T _ _))))
    exact (congrArg (· * T (v l).1) (hψ (c l)).symm).trans (map_mul T _ _).symm
  · have h := hdet.map σ.symm
    rw [AlgEquiv.map_det] at h
    convert h using 2
    ext a b
    exact vectorFieldDerivation_transportVectorField e U (v a) (f b)
  · have hact : ∀ (P : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U))
        (s : sectionsModule X M (e.hom.left ⁻¹ᵁ U)),
        (T P • (show sectionsModule Y ((transportModules e).obj M) U from s) :
          sectionsModule Y ((transportModules e).obj M) U) = (P • s :) := fun P s => by
      refine congrArg (fun Q : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U) => Q • s) ?_
      exact (transportOperators_transportOperators e.hom_inv_id _
        (inv_preimage_hom_preimage e U).le le_rfl P).trans (Subtype.ext rfl)
    refine ⟨?_, fun s => ?_⟩
    · have : Module.Finite (differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U))
          (sectionsModule X M (e.hom.left ⁻¹ᵁ U)) := hlat.1
      exact Module.Finite.of_surjective (σ := T.toRingHom)
        (R := differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U))
        (M := sectionsModule X M (e.hom.left ⁻¹ᵁ U))
        (P := sectionsModule Y ((transportModules e).obj M) U)
        { toFun := fun s => s
          map_add' := fun _ _ => rfl
          map_smul' := fun P s => (hact P s).symm } fun s => ⟨s, rfl⟩
    · obtain ⟨r, m, hs, hm⟩ := hlat.2 s
      let ι : (sectionsAt (e.hom.left ⁻¹ᵁ U)).obj M →
          (sectionsAt U).obj ((transportModules e).obj M) :=
        fun y => y
      have key : ∀ y, y ∈ (combination (functionOperators X (e.hom.left ⁻¹ᵁ U)) m).range →
          ι y ∈ (combination (functionOperators Y U) fun a => ι (m a)).range := by
        rintro _ ⟨c, rfl⟩
        refine ⟨fun a => σ.symm (c a), (combination_apply _ _ _).trans
          ((Finset.sum_congr rfl fun a _ => ?_).trans
            (congrArg ι (combination_apply _ _ c)).symm)⟩
        exact (congrArg (· • (show sectionsModule Y ((transportModules e).obj M) U from m a))
          (hψ (c a)).symm).trans (hact _ _)
      refine ⟨r, fun a => ι (m a), fun y hy => key y (hs y hy), fun j a => ?_⟩
      exact (hact (v j).1 (m a)).symm ▸ key _ (hm j a)

end Transport

/-- A module invariant under an automorphism has fields with stable lattices on the image of an
open on which it has them. -/
theorem HasFieldLattices.image [CharZero k] (e : X ≅ X) (i : (transportModules e).obj M ≅ M)
    {U : X.left.Opens} (h : HasFieldLattices M d U) :
    HasFieldLattices M d (e.inv.left ⁻¹ᵁ U) := by
  refine (HasFieldLattices.transport e _ ?_).of_iso i
  rwa [← Scheme.Hom.comp_preimage, ← Over.comp_left, e.hom_inv_id]

end Semipurity
