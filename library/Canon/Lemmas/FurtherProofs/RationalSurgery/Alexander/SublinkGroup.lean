/-
The group of a link with the last component left out.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.LinkAbelianization

/-!
# The group of a link with the last component left out

Let `L` be a link with `n + 1` components in the 3-sphere and `L'` the link of its first `n`
components.  The complement of `L` lies in that of `L'`, and the inclusion induces a surjection
of the groups that sends meridians of the first `n` components to meridians and whose kernel is
the normal closure of any meridian of the last component: the solid torus of that component is
filled back in (`Knot.Tube.exists_monoidHom_comp_map_inclusionOf`).

## Main result

* `Knot.Link.exists_monoidHom_sublink_castSucc`: this surjection.
-/

open scoped Manifold
open Metric FundamentalGroup unitInterval

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open FurtherProofs.RationalSurgery

namespace Link

open _root_.Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))

/-- The complement of the first `n` components is the complement of the set of all components but
the last. -/
theorem coe_complement_sublink_castSucc :
    ((L.sublink Fin.castSuccEmb).complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      L.complementOf (Finset.univ.erase (Fin.last n)) := by
  ext y
  change y ∈ (L.sublink Fin.castSuccEmb).complement ↔ y ∈ L.complementOf _
  rw [mem_complement, mem_complementOf]
  constructor
  · intro h i hi t
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hi).1
    exact h j t
  · intro h i t
    exact h i.castSucc (Finset.mem_erase.2 ⟨(Fin.castSucc_lt_last i).ne, Finset.mem_univ _⟩) t

/-- The inclusion of the complement of a link into the complement of its first `n` components. -/
def inclusionCastSucc : C(L.complement, (L.sublink Fin.castSuccEmb).complement) where
  toFun y := ⟨y.1, (mem_complement _ _).2 fun i t => (mem_complement L y.1).1 y.2 i.castSucc t⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The meridian of the last component bounds its disc in the complement of the first `n`
components. -/
theorem map_inclusionCastSucc_meridianClass (T : Tube L) :
    FundamentalGroup.map L.inclusionCastSucc (T.basePoint (Fin.last n))
      (T.meridianClass (Fin.last n)) = 1 := by
  -- the meridian bounds its disc in the complement of the other components
  let f : C(ℂ, (L.sublink Fin.castSuccEmb).complement) :=
    ⟨fun z => ⟨T (Fin.last n) (0, z), (mem_complement _ _).2 fun i t h =>
      (Fin.castSucc_lt_last i).ne (T.injective ((T.core i.castSucc t).trans h)).1⟩,
      Continuous.subtype_mk ((T.continuous (Fin.last n)).comp (by fun_prop)) _⟩
  let q : Path (1 : ℂ) 1 :=
    { toFun := fun s => Complex.exp (2 * Real.pi * s * Complex.I)
      source' := by simp
      target' := by simp }
  have hq : q.Homotopic (Path.refl 1) := SimplyConnectedSpace.paths_homotopic _ _
  have h2 : FundamentalGroup.map L.inclusionCastSucc (T.basePoint (Fin.last n))
      (T.meridianClass (Fin.last n)) =
        fromPath (Path.Homotopic.Quotient.mk ((q.map f.continuous).cast rfl rfl)) := by
    refine congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_)))
    apply Subtype.ext
    show T (Fin.last n) (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
      T (Fin.last n) (0, Complex.exp (2 * Real.pi * s * Complex.I))
    simp
  rw [h2]
  exact congrArg fromPath (Quotient.sound (hq.map f))

/-- **Leaving out the last component.**  The inclusion of the complement of `L` into that of its
first `n` components induces a surjection of the groups, which sends meridians of these
components to meridians and whose kernel is the normal closure of any meridian of the last
component. -/
theorem exists_monoidHom_sublink_castSucc (x : L.complement) :
    ∃ (y : (L.sublink Fin.castSuccEmb).complement)
      (j : FundamentalGroup L.complement x →*
        FundamentalGroup (L.sublink Fin.castSuccEmb).complement y),
      Function.Surjective j ∧
        (∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i.castSucc g →
          (L.sublink Fin.castSuccEmb).IsMeridian i (j g)) ∧
        ∀ g : FundamentalGroup L.complement x, L.IsMeridian (Fin.last n) g →
          j.ker = Subgroup.normalClosure {g} := by
  refine ⟨L.inclusionCastSucc x, FundamentalGroup.map L.inclusionCastSucc x, ?_⟩
  have hS : Finset.univ.erase (Fin.last n) ⊆ (Finset.univ : Finset (Fin (n + 1))) :=
    Finset.erase_subset _ _
  -- the two complements as complements of sets of components
  let A : L.complement ≃ₜ L.complementOf Finset.univ :=
    Homeomorph.setCongr (congrArg SetLike.coe L.complementOf_univ.symm)
  let B : L.complementOf (Finset.univ.erase (Fin.last n)) ≃ₜ
      (L.sublink Fin.castSuccEmb).complement :=
    Homeomorph.setCongr L.coe_complement_sublink_castSucc.symm
  let eA : FundamentalGroup L.complement x ≃* FundamentalGroup (L.complementOf Finset.univ) (A x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (A : C(L.complement, L.complementOf Finset.univ)) x)
      (map_homeomorph_bijective A x)
  have hfac : ∀ g, FundamentalGroup.map L.inclusionCastSucc x g =
      FundamentalGroup.map (B : C(L.complementOf (Finset.univ.erase (Fin.last n)),
        (L.sublink Fin.castSuccEmb).complement)) (L.inclusionOf hS (A x))
        (FundamentalGroup.map (L.inclusionOf hS) (A x) (eA g)) := by
    intro g
    induction g using Quotient.inductionOn with
    | _ l => rfl
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    inferInstance
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  refine ⟨fun h => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨h', rfl⟩ := (map_homeomorph_bijective B (L.inclusionOf hS (A x))).2 h
    obtain ⟨g', rfl⟩ := T.map_inclusionOf_surjective hS (A x) h'
    obtain ⟨g, rfl⟩ := eA.surjective g'
    exact ⟨g, hfac g⟩
  · rintro i g ⟨T₀, hT₀, γ, rfl⟩
    refine ⟨(T₀.relabel Fin.castSuccEmb fun _ => false).copy (L.sublink Fin.castSuccEmb)
      fun _ _ => rfl, fun j => hT₀ j.castSucc, γ.map L.inclusionCastSucc.continuous, ?_⟩
    rw [map_fundamentalGroupMulEquivOfPath]
    rfl
  · refine le_antisymm (fun h hh => ?_) (Subgroup.normalClosure_le_normal ?_)
    · -- the quotient by the meridian factors through the group of the first `n` components
      suffices key : ∀ (G : Type) [Group G] (φ₀ : FundamentalGroup L.complement x →* G),
          φ₀ g = 1 → φ₀ h = 1 from (QuotientGroup.eq_one_iff h).1
        (key _ (QuotientGroup.mk' (Subgroup.normalClosure {g}))
          ((QuotientGroup.eq_one_iff g).2 (Subgroup.subset_normalClosure (Set.mem_singleton g))))
      intro G _ φ₀ hφ₀
      let φ : FundamentalGroup (L.complementOf Finset.univ) (A x) →* G :=
        φ₀.comp eA.symm.toMonoidHom
      have hφ : ∀ k, φ (eA k) = φ₀ k := fun k => congrArg φ₀ (eA.symm_apply_apply k)
      have hkill : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          i ∉ Finset.univ.erase (Fin.last n) → KillsLoop φ (T.meridianOf Finset.univ i) := by
        intro i hi hi'
        obtain rfl : i = Fin.last n := by
          by_contra hne
          exact hi' (Finset.mem_erase.2 ⟨hne, hi⟩)
        have := L.pathConnectedSpace_complement_sphere
        let γ : Path (T.basePoint (Fin.last n)) x := PathConnectedSpace.somePath _ _
        have hm : L.IsMeridian (Fin.last n)
            (fundamentalGroupMulEquivOfPath γ (T.meridianClass (Fin.last n))) := ⟨T, ho, γ, rfl⟩
        obtain ⟨u, hu⟩ := hg.exists_conj hm
        -- the meridian class of the tube represents the meridian loop
        have hrep : RepresentsLoop (T.meridianClass (Fin.last n))
            ((A.symm : C(L.complementOf Finset.univ, L.complement)).comp
              (T.meridianOf Finset.univ (Fin.last n))) := by
          refine ⟨(Path.refl (T.basePoint (Fin.last n))).cast rfl rfl, ?_⟩
          refine (fundamentalGroupMulEquivOfPath_refl _).trans ?_
          refine congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
            (Path.ext (funext fun s => ?_)))
          apply Subtype.ext
          show T (Fin.last n) (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
              Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
            T (Fin.last n) (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
          rw [Circle.coe_exp]
          simp
        refine KillsLoop.of_representsLoop
          (g₀ := eA (fundamentalGroupMulEquivOfPath γ (T.meridianClass (Fin.last n))))
          (((representsLoop_mulEquivOfPath_iff γ).2 hrep).map
            (A : C(L.complement, L.complementOf Finset.univ))) ?_
        rw [hφ, hu, map_mul, map_mul, map_inv, hφ₀, mul_one, mul_inv_cancel]
      obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf hS φ hkill
      have h1 : FundamentalGroup.map (L.inclusionOf hS) (A x) (eA h) = 1 :=
        (map_homeomorph_bijective B (L.inclusionOf hS (A x))).1
          (((hfac h).symm.trans hh).trans (map_one _).symm)
      rw [← hφ h, ← DFunLike.congr_fun hψ (eA h), MonoidHom.comp_apply, h1, map_one]
    · rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
      obtain ⟨T₀, hT₀, γ, rfl⟩ := hg
      rw [map_fundamentalGroupMulEquivOfPath, L.map_inclusionCastSucc_meridianClass, map_one]

end Link

end FurtherProofs.RationalSurgery.Knot
