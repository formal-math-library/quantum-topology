/-
The cup pairing with the class of the meridian disc of an open solid torus.
-/
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Canon.Lemmas.Knot.HalfSolvable.RationalCochains
import Canon.Lemmas.Knot.HalfSolvable.TubeLoops
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.MixedLemmas.Duality.All
import Canon.Lemmas.MixedLemmas.Duality.CupPairing

/-!
# The class dual to the meridian disc of an open solid torus

Let `μ` be an integral cochain of `S¹ × ℂ` which is a cocycle off the core and has the value one
on the meridian.  Then `δμ` has compact support, and its cup pairing with a cocycle `ψ` is, up to a
sign which depends on the orientation only, the value of `ψ` on the longitude.

## Main results

* `Knot.HalfSolvable.exists_cupPairing_coboundary_eq`.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex
open scoped unitInterval

noncomputable section

namespace Knot.HalfSolvable

open Knot.GordonLitherland (argCochain isVanishingOn_coboundary_argCochain
  argCochain_ofPath_circle)

/-- The core circle of the solid torus. -/
def core : Set (Circle × ℂ) := univ ×ˢ {0}

/-- The core is compact. -/
theorem isCompact_core : IsCompact core := isCompact_univ.prod isCompact_singleton

/-- The complement of the core. -/
theorem compl_core : coreᶜ = offCore := by
  ext p
  simp [core, offCore]

/-- The angle of the disc coordinate, as a cochain. -/
def meridianCochain : singularCochain (Circle × ℂ) ℤ 1 :=
  singularCochainMap ℤ ℤ 1 ⟨Prod.snd, continuous_snd⟩ (argCochain 0)

/-- The angle of the circle coordinate, as a cochain. -/
def longitudeCochain : singularCochain (Circle × ℂ) ℤ 1 :=
  singularCochainMap ℤ ℤ 1 ⟨fun p => (p.1 : ℂ), by fun_prop⟩ (argCochain 0)

/-- The angle of the disc coordinate is a cocycle off the core. -/
theorem isVanishingOn_coboundary_meridianCochain :
    IsVanishingOn (singularCoboundary ℤ (Circle × ℂ) ℤ 1 meridianCochain) offCore := by
  intro τ hτ
  rw [meridianCochain, ← singularCochainMap_singularCoboundary, singularCochainMap_apply]
  exact isVanishingOn_coboundary_argCochain 0 _ fun t => by
    rw [toMap_toSSet_map]
    exact hτ t

/-- The angle of the circle coordinate is a cocycle. -/
theorem coboundary_longitudeCochain :
    singularCoboundary ℤ (Circle × ℂ) ℤ 1 longitudeCochain = 0 := by
  funext τ
  rw [longitudeCochain, ← singularCochainMap_singularCoboundary, singularCochainMap_apply]
  exact isVanishingOn_coboundary_argCochain 0 _ fun t => by
    rw [toMap_toSSet_map]
    exact Circle.coe_ne_zero _

/-- A circle of positive radius around `0` winds once. -/
theorem argCochain_loop (c : C(Circle, ℂ)) {r : ℝ} (hr : 0 < r)
    (hc : ∀ z : Circle, c z = r * (z : ℂ)) :
    argCochain 0 (ofPath ((Circle.loop 0 1).map c.continuous)) = 1 :=
  argCochain_ofPath_circle 0 hr _ fun t => by
    simp only [Path.map_coe, Function.comp_apply, hc, zero_add]
    change (r : ℂ) * (Circle.exp (0 + (1 : ℤ) * (t : ℝ) * (2 * Real.pi)) : ℂ) = _
    rw [Circle.coe_exp, Int.cast_one, zero_add, one_mul, mul_comm (t : ℝ)]

/-- A constant loop does not wind. -/
theorem argCochain_loop_const (c : C(Circle, ℂ)) {a : ℂ} (ha : a ≠ 0) (hc : ∀ z, c z = a) :
    argCochain 0 (ofPath ((Circle.loop 0 1).map c.continuous)) = 0 := by
  have hφ := singularCochainMap_restrict_mem_cocycles (isVanishingOn_coboundary_argCochain 0)
  rw [singularCocycles_one_eq] at hφ
  have h := SingularCochain.map_ofPath_refl hφ (⟨a, ha⟩ : ({0}ᶜ : Set ℂ))
  rw [singularCochainMap_restrict_ofPath] at h
  rw [← h]
  exact congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => hc _)

/-- The values of the two angles on the longitude and on the meridian. -/
theorem angle_values :
    longitudeCochain (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) = 1 ∧
    longitudeCochain (ofPath ((Circle.loop 0 1).map meridianMap.continuous)) = 0 ∧
    meridianCochain (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) = 0 ∧
    meridianCochain (ofPath ((Circle.loop 0 1).map meridianMap.continuous)) = 1 := by
  simp only [longitudeCochain, meridianCochain, singularCochainMap_apply,
    SingularSimplex.toSSet_map_ofPath]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => ?_)).trans
      (argCochain_loop ⟨fun z => (z : ℂ), by fun_prop⟩ one_pos fun z =>
        show (z : ℂ) = _ by rw [Complex.ofReal_one, one_mul])
    rfl
  · refine (congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => ?_)).trans
      (argCochain_loop_const (ContinuousMap.const _ 1) one_ne_zero fun z => rfl)
    exact show ((1 : Circle) : ℂ) = 1 from Circle.coe_one
  · refine (congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => ?_)).trans
      (argCochain_loop_const (ContinuousMap.const _ 1) one_ne_zero fun z => rfl)
    rfl
  · refine (congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => ?_)).trans
      (argCochain_loop ⟨fun z => (z : ℂ), by fun_prop⟩ one_pos fun z =>
        show (z : ℂ) = _ by rw [Complex.ofReal_one, one_mul])
    rfl

/-- The class of the core circle with compact support. -/
def coreClass : singularCochain (Circle × ℂ) ℚ 2 :=
  singularCoboundary ℚ (Circle × ℂ) ℚ 1 (ratCochain meridianCochain)

/-- The class of the core circle vanishes off the core. -/
theorem isVanishingOn_coreClass : IsVanishingOn coreClass coreᶜ := by
  rw [coreClass, compl_core, ← ratCochain_singularCoboundary]
  exact isVanishingOn_coboundary_meridianCochain.ratCochain

/-- The class of the core circle is a cocycle with compact support. -/
theorem coreClass_mem : coreClass ∈ compactSupportCocycles (univ : Set (Circle × ℂ)) 2 :=
  mem_compactSupportCocycles.2 ⟨⟨core, isCompact_core, subset_univ _, isVanishingOn_coreClass⟩,
    singularCoboundary_singularCoboundary 1 _⟩

/-- If the class of the core circle is, up to a coboundary with compact support, a multiple of an
integral class, the factor is the inverse of an integer. -/
theorem exists_mul_eq_one {k : ℚ} {α : singularCochain (Circle × ℂ) ℤ 2}
    (hα : singularCoboundary ℤ (Circle × ℂ) ℤ 2 α = 0)
    (h : coreClass - k • ratCochain α ∈
      compactSupportCoboundaries (univ : Set (Circle × ℂ)) 2) :
    ∃ m : ℤ, k * m = 1 := by
  obtain ⟨η, ⟨K, hK, -, hηK⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 h
  obtain ⟨R, hR0, hR⟩ := (hK.image continuous_snd).isBounded.exists_pos_norm_le
  set r : ℝ := R + 1
  let disc : C(ℂ, Circle × ℂ) := ⟨fun w => (1, w), by fun_prop⟩
  let c : C(Circle, ℂ) := ⟨fun z => r * (z : ℂ), by fun_prop⟩
  let γ := (Circle.loop 0 1).map c.continuous
  -- the integral class is a coboundary on the disc
  obtain ⟨β, hβ⟩ : ∃ β : singularCochain ℂ ℤ 1,
      singularCoboundary ℤ ℂ ℤ 1 β = singularCochainMap ℤ ℤ 2 disc α := by
    have hd : singularCochainMap ℤ ℤ 2 disc α ∈ singularCocyclesB ℤ ℂ ℤ 2 := by
      rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary, hα,
        map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1
      ((subsingleton_singularCohomology_of_contractibleSpace ℤ ℂ ℤ two_ne_zero).elim
        (Submodule.Quotient.mk ⟨_, hd⟩) 0)
  set ξ : singularCochain ℂ ℚ 1 := singularCochainMap ℚ ℚ 1 disc (ratCochain meridianCochain - η) -
    k • ratCochain β
  have hξ : ξ ∈ SingularCochain.oneCocycles ℂ ℚ := by
    have h' : ξ ∈ singularCocyclesB ℚ ℂ ℚ 1 := by
      rw [singularCocyclesB, LinearMap.mem_ker, map_sub, ← singularCochainMap_singularCoboundary,
        map_sub, hη, show singularCoboundary ℚ (Circle × ℂ) ℚ 1 (ratCochain meridianCochain) =
          coreClass from rfl, sub_sub_cancel, map_smul, map_smul, ← ratCochain_singularCoboundary,
        hβ, ratCochain_singularCochainMap, sub_self]
    rw [singularCocycles_one_eq] at h'
    exact h'
  have h0 : ξ (ofPath γ) = 0 := by
    rw [SingularCochain.map_ofPath_eq_of_homotopic hξ
      (SimplyConnectedSpace.paths_homotopic γ (Path.refl _)), SingularCochain.map_ofPath_refl hξ]
  have hm : meridianCochain (ofPath (γ.map disc.continuous)) = 1 := by
    rw [meridianCochain, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath,
      ← argCochain_loop c (by positivity : 0 < r) fun z => rfl]
    exact congrArg _ (ofPath_eq_ofPath_of_forall _ _ fun s => rfl)
  have he : η (ofPath (γ.map disc.continuous)) = 0 := hηK _ fun t ht => by
    rw [toMap_ofPath] at ht
    have h := hR _ ⟨_, ht, rfl⟩
    simp only [γ, Path.map_coe, Function.comp_apply, disc, c, ContinuousMap.coe_mk, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, r] at h
    rw [abs_of_pos (by positivity)] at h
    linarith
  refine ⟨β (ofPath γ), ?_⟩
  change singularCochainMap ℚ ℚ 1 disc (ratCochain meridianCochain - η) (ofPath γ) -
    k * (β (ofPath γ) : ℚ) = 0 at h0
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath] at h0
  change (meridianCochain (ofPath (γ.map disc.continuous)) : ℚ) -
    η (ofPath (γ.map disc.continuous)) - k * (β (ofPath γ) : ℚ) = 0 at h0
  rw [hm, he, Int.cast_one, sub_zero, sub_eq_zero] at h0
  exact h0.symm

/-- A rational cocycle is its value on the longitude times the angle of the circle coordinate,
up to a coboundary. -/
theorem sub_smul_longitude_mem {ψ : singularCochain (Circle × ℂ) ℚ 1}
    (hψ : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1) :
    ψ - ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) • ratCochain longitudeCochain ∈
      singularCoboundariesB ℚ (Circle × ℂ) ℚ 1 := by
  set a := ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous))
  set χ := ψ - a • ratCochain longitudeCochain with hχdef
  have hχ : χ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1 := by
    refine Submodule.sub_mem _ hψ (Submodule.smul_mem _ _ ?_)
    rw [singularCocyclesB, LinearMap.mem_ker, ← ratCochain_singularCoboundary,
      coboundary_longitudeCochain]
    funext τ
    simp [ratCochain]
  let j : C(Circle, Circle × ℂ) := ⟨fun z => (z, 0), by fun_prop⟩
  let p : C(Circle × ℂ, Circle) := ⟨Prod.fst, continuous_fst⟩
  let H : (ContinuousMap.id (Circle × ℂ)).Homotopy (j.comp p) :=
    { toFun := fun q => (q.2.1, ((1 - (q.1 : ℝ) : ℝ) : ℂ) * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [j, p] }
  have h1 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ 1 H ⟨χ, hχ⟩
  rw [singularCochainMap_id, LinearMap.id_apply, singularCochainMap_comp,
    LinearMap.comp_apply] at h1
  change χ - singularCochainMap ℚ ℚ 1 p (singularCochainMap ℚ ℚ 1 j χ) ∈ _ at h1
  have hj : singularCochainMap ℚ ℚ 1 j χ ∈ singularCocyclesB ℚ Circle ℚ 1 := by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hχ, map_zero]
  -- the value on the circle is the value on the longitude
  have hcoll : singularCochainMap ℚ ℚ 1 j χ (ofPath (Circle.loop 0 1)) = 0 := by
    have hχ' : χ ∈ SingularCochain.oneCocycles (Circle × ℂ) ℚ := by
      have h := hχ
      rw [singularCocycles_one_eq] at h
      exact h
    rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
    let L : C(Circle, Circle × ℂ) := longitudeMap
    let Hc : j.Homotopy L :=
      { toFun := fun q => (q.2, ((q.1 : ℝ) : ℂ))
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by simp [j]
        map_one_left := fun x => by simp [L, longitudeMap] }
    have h2 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ 1 Hc ⟨χ, hχ⟩
    rw [singularCoboundaries_one_eq] at h2
    obtain ⟨v, hv⟩ := (SingularCochain.mem_oneCoboundariesSubmodule ℚ).1 h2
    have h3 := hv (ofPath (Circle.loop 0 1))
    rw [δ_zero_ofPath, δ_one_ofPath, sub_self] at h3
    simp only [Pi.sub_apply, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath] at h3
    rw [sub_eq_zero] at h3
    rw [h3]
    simp only [hχdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ratCochain, L, a, angle_values.1,
      Int.cast_one, mul_one, sub_self]
  have h4 : singularCohomologyOneCircle ℚ ℚ (Submodule.Quotient.mk ⟨_, hj⟩) = 0 := by
    rw [singularCohomologyOneCircle_mk]
    exact hcoll
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1
    ((singularCohomologyOneCircle ℚ ℚ).map_eq_zero_iff.1 h4)
  have h5 : singularCochainMap ℚ ℚ 1 p (singularCochainMap ℚ ℚ 1 j χ) ∈
      singularCoboundariesB ℚ (Circle × ℂ) ℚ 1 :=
    ⟨singularCochainMap ℚ ℚ 0 p w, by
      rw [← singularCochainMap_singularCoboundary, hw]
      rfl⟩
  have := Submodule.add_mem _ h1 h5
  rwa [sub_add_cancel] at this

/-- The cup pairing of integral cochains is an integer. -/
theorem exists_cupPairing_ratCochain_eq {M : Type} [TopologicalSpace M] {n p q : ℕ}
    (O : singularChain M n → M → Prop) (W : Set M) (φ : singularCochain M ℤ p)
    (ψ : singularCochain M ℤ q) :
    ∃ m : ℤ, Oriented.cupPairing O W (ratCochain φ) (ratCochain ψ) = m := by
  rw [Oriented.cupPairing]
  split_ifs with h
  · refine ⟨Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) p q n φ ψ)
      h.choose_spec.choose, ?_⟩
    rw [← linearCombination_ratCochain]
    congr 2
    funext τ
    simp [ratCochain, cochainCupAux_apply]
  · exact ⟨0, Int.cast_zero.symm⟩

/-- The pairing of a cocycle with the class of the core circle is its value on the longitude times
the pairing of the angle. -/
theorem cupPairing_coreClass {O : singularChain (Circle × ℂ) 3 → Circle × ℂ → Prop}
    (hO : IsOrientation O) {ψ : singularCochain (Circle × ℂ) ℚ 1}
    (hψ : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1) :
    Oriented.cupPairing O univ ψ coreClass =
      Oriented.cupPairing O univ (ratCochain longitudeCochain) coreClass *
        ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) := by
  have h3 : (1 : ℕ) + 2 = 3 := rfl
  have hν : ratCochain longitudeCochain ∈ cocyclesOn (univ : Set (Circle × ℂ)) 1 := by
    rw [cocyclesOn_univ, singularCocyclesB, LinearMap.mem_ker, ← ratCochain_singularCoboundary,
      coboundary_longitudeCochain]
    funext τ
    simp [ratCochain]
  have h := sub_smul_longitude_mem hψ
  rw [← coboundariesOn_univ] at h
  have h0 := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ h3 h coreClass_mem
  rw [Oriented.cupPairing_sub_left hO isOpen_univ h3 (by rw [cocyclesOn_univ]; exact hψ)
    (Submodule.smul_mem _ _ hν) coreClass_mem,
    Oriented.cupPairing_smul_left hO isOpen_univ h3 _ hν coreClass_mem, sub_eq_zero] at h0
  rw [h0, mul_comm]

/-- The angle of the circle coordinate pairs to `1` or `-1` with the class of the core circle. -/
theorem cupPairing_longitudeCochain_coreClass
    {O : singularChain (Circle × ℂ) 3 → Circle × ℂ → Prop} (hO : IsOrientation O) :
    Oriented.cupPairing O univ (ratCochain longitudeCochain) coreClass = 1 ∨
      Oriented.cupPairing O univ (ratCochain longitudeCochain) coreClass = -1 := by
  have h3 : (1 : ℕ) + 2 = 3 := rfl
  obtain ⟨m, hm⟩ := exists_cupPairing_ratCochain_eq O univ longitudeCochain
    (singularCoboundary ℤ (Circle × ℂ) ℤ 1 meridianCochain)
  rw [ratCochain_singularCoboundary] at hm
  change Oriented.cupPairing O univ (ratCochain longitudeCochain) coreClass = m at hm
  -- the cocycle dual to the longitude
  obtain ⟨α, hα⟩ := (MixedLemmas.Duality.hasDuality_of_isOpen hO three_ne_zero
    isOpen_univ).exists_isDual h3 (Finsupp.single (ofPath
      ((Circle.loop 0 1).map longitudeMap.continuous)) 1)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
    (by simp [singularChainBoundary, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath])
  have hval : ∀ ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1,
      Oriented.cupPairing O univ ψ (ratCochain α) =
        ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) := fun ψ hψ => by
    rw [hα.cupPairing_eq hO isOpen_univ h3 (by rw [cocyclesOn_univ]; exact hψ),
      Finsupp.linearCombination_single, one_smul]
  obtain ⟨-, -, -, ⟨-, hα0⟩, -⟩ := id hα
  obtain ⟨l, hl⟩ := exists_mul_eq_one (k := m) hα0
    (Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO three_ne_zero isOpen_univ h3
      (Submodule.sub_mem _ coreClass_mem (Submodule.smul_mem _ _ hα.ratCochain_mem))
      fun ψ hψ => by
        have hψ' : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1 := by rw [← cocyclesOn_univ]; exact hψ
        rw [sub_eq_add_neg, ← neg_smul, Oriented.cupPairing_add_right hO isOpen_univ h3 hψ
          coreClass_mem (Submodule.smul_mem _ _ hα.ratCochain_mem),
          Oriented.cupPairing_smul_right hO isOpen_univ h3 _ hψ hα.ratCochain_mem,
          cupPairing_coreClass hO hψ', hm, hval ψ hψ']
        ring)
  rw [hm]
  have h1 : m * l = 1 := by exact_mod_cast hl
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> simp [h]

/-- **The pairing with the class dual to the meridian disc.**  For an orientation of `S¹ × ℂ` on
chains there is a sign `k` with: for every integral cochain `μ` which is a cocycle off the core,
with the value one on the meridian, the cup pairing of a cocycle `ψ` with `δμ` is `k` times the
value of `ψ` on the longitude. -/
theorem exists_cupPairing_coboundary_eq {O : singularChain (Circle × ℂ) 3 → Circle × ℂ → Prop}
    (hO : IsOrientation O) :
    ∃ k : ℚ, (k = 1 ∨ k = -1) ∧ ∀ μ : singularCochain (Circle × ℂ) ℤ 1,
      IsVanishingOn (singularCoboundary ℤ (Circle × ℂ) ℤ 1 μ) offCore →
      μ (ofPath ((Circle.loop 0 1).map meridianMap.continuous)) = 1 →
      ∀ ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1,
        Oriented.cupPairing O univ ψ (singularCoboundary ℚ _ ℚ 1 (ratCochain μ)) =
          k * ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) := by
  have h3 : (1 : ℕ) + 2 = 3 := rfl
  refine ⟨_, cupPairing_longitudeCochain_coreClass hO, fun μ hμ hμm ψ hψ => ?_⟩
  set m := μ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous))
  have hm0 : singularCoboundary ℤ (Circle × ℂ) ℤ 1 (m • longitudeCochain) = 0 := by
    rw [map_zsmul, coboundary_longitudeCochain, zsmul_zero]
  have hd : IsVanishingOn (singularCoboundary ℤ (Circle × ℂ) ℤ 1
      (μ - meridianCochain - m • longitudeCochain)) offCore := by
    intro τ hτ
    rw [map_sub, map_sub, hm0, sub_zero, Pi.sub_apply, hμ τ hτ,
      isVanishingOn_coboundary_meridianCochain τ hτ, sub_zero]
  obtain ⟨χ, hχ⟩ := exists_coboundary_of_longitude_meridian hd
    (by simp [Pi.sub_apply, angle_values.1, angle_values.2.2.1, m])
    (by simp [Pi.sub_apply, angle_values.2.1, angle_values.2.2.2, hμm])
  set η := ratCochain (μ - meridianCochain - m • longitudeCochain -
    singularCoboundary ℤ (Circle × ℂ) ℤ 0 χ) with hηdef
  have hη : η ∈ compactSupportCochains (univ : Set (Circle × ℂ)) 1 :=
    ⟨core, isCompact_core, subset_univ _, by rw [compl_core]; exact hχ.ratCochain⟩
  have hδ : singularCoboundary ℚ (Circle × ℂ) ℚ 1 (ratCochain μ) =
      coreClass + singularCoboundary ℚ (Circle × ℂ) ℚ 1 η := by
    rw [hηdef, coreClass, ← ratCochain_singularCoboundary, ← ratCochain_singularCoboundary,
      ← ratCochain_singularCoboundary, ← ratCochain_add]
    congr 1
    rw [map_sub, map_sub, map_sub, hm0, singularCoboundary_singularCoboundary, sub_zero, sub_zero,
      add_sub_cancel]
  have hψ' : ψ ∈ cocyclesOn (univ : Set (Circle × ℂ)) 1 := by rw [cocyclesOn_univ]; exact hψ
  rw [hδ, Oriented.cupPairing_add_right hO isOpen_univ h3 hψ' coreClass_mem
      (compactSupportCoboundaries_le_compactSupportCocycles _ _
        (mem_compactSupportCoboundaries_succ.2 ⟨η, hη, rfl⟩)),
    Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ h3 hψ'
      (mem_compactSupportCoboundaries_succ.2 ⟨η, hη, rfl⟩), add_zero, cupPairing_coreClass hO hψ]

end Knot.HalfSolvable
