/-
Resolutions whose duals are resolutions.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Duality
import Canon.Lemmas.Homology.ProjectiveSplice
import Canon.Lemmas.LanglandsStatement.DualityVanishing
import Canon.Lemmas.LanglandsStatement.ExtTransport

/-!
# Resolutions whose duals are resolutions

A resolution of length `l` of a left module by finitely generated projective modules, the dual of
which is exact except at the last place, is a pair of projective resolutions, of the module and
of the homology of the dual at the last place, with the terms of one the forms on the terms of
the other in complementary degrees. This is the datum asked by the transfer of vanishing by
duality. Holonomic modules over a differential frame have it, with a holonomic dual.

## Main results

* `Monodromic.exists_dual_resolutions`: the two resolutions.
* `DifferentialFrame.HasCharDimLE.exists_dual_resolutions`: for holonomic modules.
* `Monodromic.Weyl.exists_leftToRight_iso`: a right module over the Weyl algebra comes from a
  left one.
-/

noncomputable section

open CategoryTheory Limits MulOpposite

universe u v

namespace Monodromic

variable {A : Type u} [Ring A] {P : ℕ → Type u} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
  (d : ∀ i, P (i + 1) →ₗ[A] P i)

/-- The forms on the last term that come from the term before it. -/
def topBoundaries : ∀ l : ℕ, Submodule Aᵐᵒᵖ (P l →ₗ[A] A)
  | 0 => ⊥
  | j + 1 => LinearMap.range (dualPrecomp (d j))

/-- The forms on the term in the place complementary to `q`. -/
private abbrev Reversed (P : ℕ → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    (l q : ℕ) : Type u := (i : {i : ℕ // i + q = l}) → (P i.1 →ₗ[A] A)

/-- The differential of the reversed dual. -/
private def reversedD (l q : ℕ) :
    Reversed (A := A) P l (q + 1) →ₗ[Aᵐᵒᵖ] Reversed (A := A) P l q :=
  LinearMap.pi fun i => match i with
    | ⟨0, _⟩ => 0
    | ⟨j + 1, h⟩ => (dualPrecomp (d j)).comp
        (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun i : {i : ℕ // i + (q + 1) = l} => P i.1 →ₗ[A] A)
          ⟨j, by omega⟩)

/-- The only factor of the forms in the complementary place. -/
private def place (l p q : ℕ) (h : p + q = l) :
    Reversed (A := A) P l q ≃ₗ[Aᵐᵒᵖ] (P p →ₗ[A] A) :=
  LinearEquiv.ofBijective
    (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun i : {i : ℕ // i + q = l} => P i.1 →ₗ[A] A) ⟨p, h⟩)
    ⟨fun x y hxy => funext fun ⟨i, hi⟩ => by
      obtain rfl : i = p := by omega
      exact hxy, fun φ => ⟨fun ⟨i, hi⟩ => (show i = p by omega) ▸ φ, rfl⟩⟩

/-- The dual of a finitely generated projective module is projective. -/
theorem projective_dual (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] : Module.Projective Aᵐᵒᵖ (M →ₗ[A] A) := by
  classical
  obtain ⟨m, s, t, -, -, hst⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  have : Module.Projective Aᵐᵒᵖ ((Fin m → A) →ₗ[A] A) :=
    Module.Projective.of_equiv (ProjectiveDual.dualVectorEquiv A (Fin m)).symm
  exact Module.Projective.of_split (LinearMap.lcomp Aᵐᵒᵖ A s) (LinearMap.lcomp Aᵐᵒᵖ A t)
    (LinearMap.ext fun φ => LinearMap.ext fun x => congrArg φ (LinearMap.congr_fun hst x))

/-- A resolution of length `l` by finitely generated projective modules with dual exact except at
the last place gives resolutions of the module and of the homology of the dual at the last place,
dual to each other in complementary degrees. -/
theorem exists_dual_resolutions [∀ i, Module.Projective A (P i)] [∀ i, Module.Finite A (P i)]
    {M : ModuleCat.{u} A} (ε : P 0 →ₗ[A] M) (hε : Function.Surjective ε)
    (hε₀ : Function.Exact (d 0) ε) (hd : ∀ i, Function.Exact (d (i + 1)) (d i)) (l : ℕ)
    (hinj : 0 < l → Function.Injective (dualPrecomp (d 0)))
    (hdual : ∀ i, i + 1 < l → Function.Exact (dualPrecomp (d i)) (dualPrecomp (d (i + 1)))) :
    ∃ (R : ProjectiveResolution M)
      (R' : ProjectiveResolution (ModuleCat.of Aᵐᵒᵖ ((P l →ₗ[A] A) ⧸ topBoundaries d l)))
      (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[Aᵐᵒᵖ] (R.complex.X p →ₗ[A] A))),
      (∀ p, Module.Finite A (R.complex.X p)) ∧
      (∀ p, Subsingleton (P p) → IsZero (R.complex.X p)) ∧
      (∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
        θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
          dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x)) ∧
      IsZero (R'.complex.X (l + 1)) := by
  classical
  let K : ChainComplex (ModuleCat.{u} A) ℕ := ChainComplex.of
    (fun i => ModuleCat.of A (P i)) (fun i => ModuleCat.ofHom (d i))
    fun i => ModuleCat.hom_ext (hd i).linearMap_comp_eq_zero
  let K' : ChainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℕ := ChainComplex.of
    (fun q => ModuleCat.of Aᵐᵒᵖ (Reversed (A := A) P l q))
    (fun q => ModuleCat.ofHom (reversedD d l q)) fun q => ModuleCat.hom_ext <| by
      refine LinearMap.ext fun x => funext fun ⟨i, hi⟩ => ?_
      match i, hi with
      | 0, _ => rfl
      | 1, _ => exact map_zero (dualPrecomp (d 0))
      | j + 2, hi =>
        change ((x ⟨j, by omega⟩).comp (d j)).comp (d (j + 1)) = 0
        rw [LinearMap.comp_assoc, (hd j).linearMap_comp_eq_zero, LinearMap.comp_zero]
  have hproj : ∀ i, Projective (K.X i) := fun i =>
    (IsProjective.iff_projective _).1 (inferInstanceAs (Module.Projective A (P i)))
  have hproj' : ∀ q, Projective (K'.X q) := fun q => by
    refine (IsProjective.iff_projective _).1 ?_
    change Module.Projective Aᵐᵒᵖ (Reversed (A := A) P l q)
    rcases le_or_gt q l with hq | hq
    · have := projective_dual (A := A) (P (l - q))
      exact Module.Projective.of_equiv (place l (l - q) q (by omega)).symm
    · have : IsEmpty {i : ℕ // i + q = l} := ⟨fun i => by have := i.2; omega⟩
      exact Module.Projective.of_free
  have dK : ∀ i, K.d (i + 1) i = ModuleCat.ofHom (d i) := fun i =>
    ChainComplex.of_d (fun i => ModuleCat.of A (P i)) (fun i => ModuleCat.ofHom (d i)) i
  have dK' : ∀ q, K'.d (q + 1) q = ModuleCat.ofHom (reversedD d l q) := fun q =>
    ChainComplex.of_d (fun q => ModuleCat.of Aᵐᵒᵖ (Reversed (A := A) P l q))
      (fun q => ModuleCat.ofHom (reversedD d l q)) q
  have hK : ∀ i, K.ExactAt (i + 1) := fun i => by
    rw [K.exactAt_iff' (i + 2) (i + 1) i (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (K.d (i + 1 + 1) (i + 1)).hom (K.d (i + 1) i).hom
    rw [dK, dK]
    exact hd i
  have hK' : ∀ q, K'.ExactAt (q + 1) := fun q => by
    rw [K'.exactAt_iff' (q + 2) (q + 1) q (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    replace hx : reversedD d l q x = 0 := by
      change (K'.d (q + 1) q).hom x = 0 at hx
      rwa [dK'] at hx
    suffices ∃ y, reversedD d l (q + 1) y = (x : Reversed (A := A) P l (q + 1)) by
      obtain ⟨y, hy⟩ := this
      refine ⟨y, ?_⟩
      change (K'.d (q + 1 + 1) (q + 1)).hom y = x
      rw [dK']
      exact hy
    rcases le_or_gt (q + 1) l with hq | hq
    · obtain ⟨i, hi⟩ : ∃ i, i + (q + 1) = l := ⟨l - (q + 1), by omega⟩
      have hxi : dualPrecomp (d i) (x ⟨i, hi⟩) = 0 := congrFun hx ⟨i + 1, by omega⟩
      cases i with
      | zero =>
        refine ⟨0, (place l 0 (q + 1) hi).injective ?_⟩
        rw [map_zero, map_zero]
        exact (hinj (by omega) (hxi.trans (map_zero _).symm)).symm
      | succ j =>
        obtain ⟨φ, hφ⟩ := ((hdual j (by omega)) _).1 hxi
        obtain ⟨y, rfl⟩ := (place (A := A) (P := P) l j (q + 2) (by omega)).surjective φ
        exact ⟨y, (place l (j + 1) (q + 1) hi).injective hφ⟩
    · exact ⟨0, funext fun ⟨i, hi⟩ => absurd hi (by omega)⟩
  let ε₀ : K'.X 0 ⟶ ModuleCat.of Aᵐᵒᵖ ((P l →ₗ[A] A) ⧸ topBoundaries d l) :=
    ModuleCat.ofHom ((topBoundaries d l).mkQ.comp
      (place (A := A) (P := P) l l 0 (add_zero l)).toLinearMap)
  have hrange : ∀ φ, φ ∈ topBoundaries d l ↔
      ∃ y, place l l 0 (add_zero l) (reversedD d l 0 y) = φ := fun φ => by
    cases l with
    | zero =>
      refine ⟨fun h => ⟨0, by rw [map_zero, map_zero]; exact ((Submodule.mem_bot _).1 h).symm⟩, ?_⟩
      rintro ⟨y, rfl⟩
      exact zero_mem _
    | succ j =>
      refine ⟨fun ⟨ψ, hψ⟩ => ?_, fun ⟨y, hy⟩ => ⟨y ⟨j, rfl⟩, hy⟩⟩
      obtain ⟨y, rfl⟩ := (place (A := A) (P := P) (j + 1) j 1 rfl).surjective ψ
      exact ⟨y, hψ⟩
  have w : K'.d 1 0 ≫ ε₀ = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    rw [dK']
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hrange _).2 ⟨y, rfl⟩)
  have : Epi ε₀ := (ModuleCat.epi_iff_surjective _).2
    ((Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _))
  have w₀ : K.d 1 0 ≫ ModuleCat.ofHom ε = 0 := by
    refine ModuleCat.hom_ext ?_
    rw [dK]
    exact hε₀.linearMap_comp_eq_zero
  have : Epi (ModuleCat.ofHom ε : K.X 0 ⟶ M) := (ModuleCat.epi_iff_surjective _).2 hε
  let R := ProjectiveResolution.ofExact K (ModuleCat.ofHom ε) w₀
    (by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      change Function.Exact (K.d 1 0).hom ε
      rw [dK]
      exact hε₀) hK
  let R' := ProjectiveResolution.ofExact K' ε₀ w
    (by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, hy⟩ := (hrange _).1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
      refine ⟨y, ?_⟩
      change (K'.d 1 0).hom y = x
      rw [dK']
      exact (place l l 0 (add_zero l)).injective hy) hK'
  refine ⟨R, R', fun p q h => place l p q h, fun p => inferInstanceAs (Module.Finite A (P p)),
    fun p hp => @ModuleCat.isZero_of_subsingleton _ _ _ hp, fun p q h h' x => ?_, ?_⟩
  · change place l (p + 1) q h' ((K'.d (q + 1) q).hom x) =
      dualPrecomp (K.d (p + 1) p).hom (place l p (q + 1) h x)
    rw [dK, dK']
    rfl
  · have : IsEmpty {i : ℕ // i + (l + 1) = l} := ⟨fun i => by have := i.2; omega⟩
    exact @ModuleCat.isZero_of_subsingleton _ _ _
      (inferInstanceAs (Subsingleton (Reversed (A := A) P l (l + 1))))

namespace Weyl

variable {k : Type u} [Field k] {ι : Type v}

/-- Every right module over the Weyl algebra is the right module made from a left one. -/
theorem exists_leftToRight_iso (M' : ModuleCat.{max u v} (WeylAlgebra k ι)ᵐᵒᵖ) :
    ∃ N : ModuleCat.{max u v} (WeylAlgebra k ι), Nonempty (leftToRight.obj N ≅ M') :=
  ⟨(ModuleCat.restrictScalars
      (WeylAlgebra.principalAntiautomorphism k ι).toRingEquiv.symm.toRingHom).obj M',
    ⟨(ModuleCat.restrictScalarsComp' _ _ (RingHom.id _) (RingHom.ext fun a =>
        ((WeylAlgebra.principalAntiautomorphism k ι).toRingEquiv.symm_apply_apply a).symm)).symm.app
      M' ≪≫ (ModuleCat.restrictScalarsId' _ rfl).app M'⟩⟩

end Weyl

end Monodromic

namespace DifferentialFrame

open MvPolynomial FilteredAlgebra

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [IsNoetherianRing R] {k : Type u} [Field k] [CharZero k] [Algebra k R]
  [Algebra.FiniteType k R]

/-- A holonomic module over a frame has dual resolutions of length `n`, and the dual module is
holonomic for the transposed frame. -/
theorem HasCharDimLE.exists_dual_resolutions (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M : ModuleCat.{v} D} (hM : Φ.HasCharDimLE M n) :
    ∃ (M' : ModuleCat.{v} Dᵐᵒᵖ) (_ : Φ.transpose.HasCharDimLE M' n)
      (S : ProjectiveResolution M) (S' : ProjectiveResolution M')
      (θ : ∀ p q : ℕ, p + q = n → (S'.complex.X q ≃ₗ[Dᵐᵒᵖ] (S.complex.X p →ₗ[D] D))),
      (∀ p, Module.Finite D (S.complex.X p)) ∧ IsZero (S.complex.X (n + 1)) ∧
      (∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : S'.complex.X (q + 1)),
        θ (p + 1) q h' ((S'.complex.d (q + 1) q).hom x) =
          Monodromic.dualPrecomp (S.complex.d (p + 1) p).hom (θ p (q + 1) h x)) ∧
      IsZero (S'.complex.X (n + 1)) := by
  obtain ⟨t, e, hproj, hinj, hex, hdimM'⟩ := Φ.exists_dual_resolution hdim hΦ hreg hM
  set F := Φ.symbolRing
  have hb : Monodromic.topBoundaries (fun i => F.cutDifferential t n i) n =
      Φ.dualBoundaries t n := by
    cases n <;> rfl
  obtain ⟨S, S', θ, hfin, hvan, hθ, hzero⟩ := Monodromic.exists_dual_resolutions
    (fun i => F.cutDifferential t n i) (e.toLinearMap.comp (F.cutAugmentation t n))
    (e.surjective.comp (F.cutAugmentation_surjective t n))
    (fun x => (e.map_eq_zero_iff).trans (F.exact_cutDifferential_augmentation t n x))
    (F.exact_cutDifferential t n) n hinj fun i hi => hex i hi.ne
  exact ⟨_, hdimM'.of_surjective (Submodule.quotEquivOfEq _ _ hb.symm).toLinearMap
    (LinearEquiv.surjective _), S, S', θ, hfin,
    hvan _ (F.subsingleton_cutModule t n.lt_succ_self), hθ, hzero⟩

end DifferentialFrame
