import Canon.AlgebraicTopology.Spectrum.SModule.SAlg
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeMonoid

/-!
# The endomorphism `cut` of the cofree spectrum on a monoid with zero

Over an infinite dimensional `U` the maps `λ`, `f ↦ (g ∘ i₂) f`, reach only functions supported on
the image of `U` under `g ∘ i₂`, which contains no complement of a finite dimensional subspace. Two
different endomorphisms of the cofree spectrum agree on all of these: the identity, and the map
that sets `f` to `0` at every point near which `f` is constantly `1` along such a complement.
-/

universe u w

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace FoundationalLemmas.CofreeMonoid

open CoordinateFree.IndexingSet (mapIsometry)
open WithLp (toLp)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {M : Type w} [MonoidWithZero M]

/-- `f` is constantly `1` on `z + Z^⊥` for some finite dimensional `Z`. -/
def IsOneNear (f : U → M) (z : U) : Prop := ∃ Z : allLevels U, ∀ x ∈ Z.1ᗮ, f (z + x) = 1

open Classical in
/-- A function with the points near which it is constantly `1` set to `0`. -/
def cutLevel {V : allLevels U} (f : Level M V) : Level M V where
  val z := if IsOneNear f.val z then 0 else f.val z
  eq_zero z hz := by rw [f.eq_zero z hz]; exact ite_self 0

/-- A shift keeps the points near which a function is constantly `1`. -/
theorem isOneNear_shift_iff {V W : allLevels U} (f : Level M V) {a z : U} (hz : z ∈ W.1ᗮ) :
    IsOneNear (f.shift W a).val z ↔ IsOneNear f.val (a + z) := by
  constructor <;> rintro ⟨Z, hZ⟩
  all_goals
    have : FiniteDimensional ℝ W.1 := W.2
    have : FiniteDimensional ℝ Z.1 := Z.2
    refine ⟨⟨Z.1 ⊔ W.1, show FiniteDimensional ℝ ↥(Z.1 ⊔ W.1) from inferInstance⟩, fun x hx => ?_⟩
    have hxZ : x ∈ Z.1ᗮ := Submodule.orthogonal_le le_sup_left hx
    have hxW : z + x ∈ W.1ᗮ := add_mem hz (Submodule.orthogonal_le le_sup_right hx)
    have h := hZ x hxZ
  · rw [Level.shift_val_of_mem _ hxW] at h
    rwa [add_assoc]
  · rw [Level.shift_val_of_mem _ hxW, ← add_assoc]
    exact h

variable [Nontrivial M]

variable (M) in
/-- The endomorphism `f ↦ cutLevel f` of the cofree spectrum. -/
def cut : spectrum (U := U) M ⟶ spectrum (U := U) M :=
  ObjectProperty.homMk
    { map := fun V => ⟨fun f => cutLevel f, continuous_top⟩
      map_base := fun V => Level.ext (funext fun z => by
        refine if_neg ?_
        rintro ⟨Z, hZ⟩
        exact zero_ne_one ((show (0 : M) = 1 from hZ 0 (zero_mem _))))
      map_structureMap := fun V W h p => by
        classical
        obtain ⟨f, a⟩ := p
        change Level M V at f
        induction a using OnePoint.rec with
        | infty =>
          refine Level.ext (funext fun z => if_neg ?_)
          rintro ⟨Z, hZ⟩
          exact zero_ne_one ((show (0 : M) = 1 from hZ 0 (zero_mem _)))
        | coe a =>
          refine Level.ext (funext fun z => ?_)
          change (cutLevel (f.shift W a.1)).val z = ((cutLevel f).shift W a.1).val z
          by_cases hz : z ∈ W.1ᗮ
          · rw [Level.shift_val_of_mem _ hz]
            exact if_congr (isOneNear_shift_iff f hz) rfl (Level.shift_val_of_mem f hz)
          · rw [Level.shift_val_of_notMem _ hz]
            exact (cutLevel _).eq_zero z hz }

/-- Over an infinite dimensional `U` the image of `g ∘ i₂` contains no `z + Z^⊥`, so a function
extended along it is nowhere constantly `1` near a point. -/
theorem not_isOneNear_extend (hU : ¬ FiniteDimensional ℝ U) (g : Isometries U 2) (f : U → M)
    (z : U) :
    ¬ IsOneNear (Function.extend g.restrictSecond.toLinearIsometry f 0) z := by
  rintro ⟨Z, hZ⟩
  let k := g.restrictSecond.toLinearIsometry
  have : FiniteDimensional ℝ Z.1 := Z.2
  have mem : ∀ x ∈ Z.1ᗮ, ∃ y, k y = z + x := fun x hx => by
    by_contra h
    exact zero_ne_one ((extend_eq_zero f h).symm.trans (hZ x hx))
  let j : U →ₗ[ℝ] U :=
    { toFun := fun a => g.toLinearIsometry (toLp 2 ![a, 0])
      map_add' := fun a b => by
        rw [← map_add]
        exact congrArg _ (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, (add_zero 0).symm⟩))
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, (smul_zero c).symm⟩)) }
  have hj : ∀ a, j a ∈ Z.1 := fun a => by
    rw [← Submodule.orthogonal_orthogonal Z.1]
    intro x hx
    obtain ⟨y₁, hy₁⟩ := mem x hx
    obtain ⟨y₀, hy₀⟩ := mem 0 (zero_mem _)
    have hx' : x = k (y₁ - y₀) := by rw [map_sub, hy₁, hy₀]; abel
    rw [hx', restrictSecond_pair]
    refine (g.toLinearIsometry.inner_map_map _ _).trans ?_
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  refine hU (FiniteDimensional.of_injective (j.codRestrict Z.1 hj) fun a b hab => ?_)
  have h : toLp 2 ![a, (0 : U)] = toLp 2 ![b, 0] :=
    g.toLinearIsometry.injective (congrArg Subtype.val hab)
  exact congrArg (fun w => w 0) h

variable (M) (𝕃 : LinearIsometriesMonad.{u, max u w} U)

omit [Nontrivial M] in
/-- Acting along a composite is acting twice. -/
theorem push_push (k l : U →ₗᵢ[ℝ] U) {V : allLevels U} (f : Level M V) :
    (push (k.comp l) f).val = (push k (push l f)).val :=
  (extend_extend k.injective l.injective f.val).symm

/-- The family `g ↦ (g ∘ i₂)`, a map `L(2) ⋉ (S ∧ E) → E`: it is `λ` itself. -/
def unitFamily : TwistedHom secondRestriction (spectrum (U := U) M).obj
    (spectrum (U := U) M).obj where
  hom g := (twisted (M := M)).hom (secondRestriction g)
  continuous_thom _ _ _ _ _ := continuous_top

end FoundationalLemmas.CofreeMonoid
