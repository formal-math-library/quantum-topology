/-
Maps of converging stable curves to the sphere, with the same marked fibres.
-/
import Canon.Lemmas.GromovWitten.Hodge.Frame
import Canon.Lemmas.GromovWitten.VirtualClass.AdaptedDiscs
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters
import Canon.Lemmas.GromovWitten.VirtualClass.NearbyFibre
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity

/-!
# Convergence of maps with marked fibres

Let stable curves tend to a stable curve by maps `h k`.  If they are marked by the fibres of maps to
the sphere over three points, then these maps, read by the `h k`, tend to that of the limit.

## Main results

* `GromovWitten.IsNearLimit.exists_model_off`: converging curves in a model family whose discs avoid
  a given point.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.tendsto_apply`: the maps converge.
-/

open Filter Function Module OnePoint Set Topology StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

/-- **Converging curves in a model family whose discs avoid a given point.** -/
theorem IsNearLimit.exists_model_off (H : IsNearLimit C D h) {x : C.carrier}
    (hx : x ∉ C.branchSet ∪ range C.mark) :
    ∃ (φ : ℕ → ℕ) (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
      (p : ℕ → Fin F.paramDim → ℂ)
      (h' : ∀ k, (F.curveFamily hN 0).carrier → (F.curveFamily hN (p k)).carrier)
      (e : ∀ k, Biholomorph (D (φ k)).carrier (F.curveFamily hN (p k)).carrier)
      (γ : Biholomorph C.carrier (F.curveFamily hN 0).carrier),
      StrictMono φ ∧ IsModelLimit F hN 0 p h' ∧ (∀ k, IsNodalIso _ _ (e k)) ∧ IsNodalIso _ _ γ ∧
        TendsToIsoBy (fun k => h (φ k)) h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv ∧
          ∃ y ∈ F.testSet (3 / 2), γ.toEquiv x = familyPoint F hN 0 y := by
  have hg : 2 < 2 * g + n := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  have := StableMappingClass.Recon.finite_automorphisms hg C
  obtain ⟨F, f, P, r, hF, hf0, hmany, hxF⟩ := exists_coverDiscs_off C
    (2 * finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
    (finite_range fun σ : automorphisms C => (σ : Equiv.Perm C.carrier) x)
    (disjoint_left.2 (forall_mem_range.2 (by
      rintro ⟨_, e, he, rfl⟩ hs
      rw [← he.image_special] at hs
      exact hx (e.toEquiv.injective.mem_set_image.1 hs))))
  have hN : ∃ f P r, F.Normalises f P r := ⟨f, P, r, hF⟩
  obtain ⟨w, hw, hlim, hiso⟩ := exists_tendsto_param_of_normalises hF hf0 hmany H.tendsto_mk
  set p : ℕ → Fin F.paramDim → ℂ := fun k => F.paramEquiv.symm (w k)
  have hp : Tendsto p atTop (𝓝 0) := by
    have := (F.paramEquiv.symm.continuous.tendsto 0).comp hlim
    rwa [map_zero] at this
  have hpw : ∀ k, F.curveFamily hN (p k) = F.curve (w k) hN (hw k) := fun k => by
    have h1 : F.familyParam (p k) = w k := by
      rw [F.familyParam_eq (by simpa [p] using hw k), F.paramEquiv.apply_symm_apply]
    simp only [CoverDiscs.curveFamily, h1]
  obtain ⟨h', H'⟩ := exists_isModelLimit hN (a := 0) (by simp) hp
  obtain ⟨N, hN'⟩ := eventually_atTop.1 hiso
  have hmono : StrictMono fun k => k + N := fun a b hab => Nat.add_lt_add_right hab N
  have hex : ∀ k, ∃ e, IsNodalIso (D (k + N)) (F.curveFamily hN (p (k + N))) e := fun k => by
    rw [hpw]
    obtain ⟨e, he⟩ := hN' (k + N) (Nat.le_add_left N k)
    exact ⟨_, he.symm⟩
  choose e he using hex
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := (H.comp hmono).exists_subseq (H'.comp hmono).isNearLimit e he
  refine ⟨fun k => φ k + N, F, hN, fun k => p (φ k + N), fun k => h' (φ k + N), fun k => e (φ k), γ,
    hmono.comp hφ, (H'.comp hmono).comp hφ, fun k => he _, hγ, hl, ?_⟩
  obtain ⟨e₀, he₀, hec⟩ := exists_iso_familyPoint F hN
  have hσ : e₀.toEquiv.symm (γ.toEquiv x) ∈ F.testSet (3 / 2) := fun s hs =>
    hxF _ ⟨⟨_, _, hγ.trans he₀.symm, rfl⟩, rfl⟩ s
      (image_mono (Metric.closedBall_subset_closedBall (by norm_num)) hs)
  exact ⟨_, hσ, by rw [← hec _ (F.testSet_subset_core (by norm_num) hσ), Equiv.apply_symm_apply]⟩

namespace FixedMaps.StableMap.IsFibreMap

variable {d : ℕ} {q : Fin 3 → OnePoint ℂ} {C : StableNodalCurve g (n + 3 * d)}
  {D : ℕ → StableNodalCurve g (n + 3 * d)} {h : ∀ k, C.carrier → (D k).carrier}
  {φ₀ : C.carrier → OnePoint ℂ} {φ : ∀ k, (D k).carrier → OnePoint ℂ}

/-- **The maps with marked fibres converge** where their domains do so. -/
theorem tendsto_apply (h₀ : IsFibreMap C q φ₀) (hφ : ∀ k, IsFibreMap (D k) q (φ k))
    (hq : Injective q) (hd : 0 < d) (H : IsNearLimit C D h) {x : C.carrier}
    (hx : x ∉ C.branchSet ∪ range C.mark) {y : ∀ k, (D k).carrier}
    (hy : ∀ V ∈ 𝓝 x, ∀ᶠ k in atTop, y k ∈ h k '' V) :
    Tendsto (fun k => φ k (y k)) atTop (𝓝 (φ₀ x)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨χ, hχ, hnχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, F, hN, p, h', e, γ, hψ, H', he, hγ, hl, u, hu, hxu⟩ := (H.comp hnχ).exists_model_off hx
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl_smul_eq hq
  have hA : A • q = standardTriple := by
    funext i
    fin_cases i
    exacts [hA0, hA1, hA2]
  have huc := F.testSet_subset_core (by norm_num) hu
  -- the maps on the model curves
  set f : ∀ k, F.Carrier (F.familyParam (p k)) (F.norm_familyParam_lt (p k)) → OnePoint ℂ :=
    fun k z => φ (ns (χ (ψ k))) ((e k).toEquiv.symm z)
  set f₀ : F.Carrier (F.familyParam 0) (F.norm_familyParam_lt 0) → OnePoint ℂ :=
    fun z => φ₀ (γ.toEquiv.symm z)
  have hf (k) : IsFibreMap (F.curve (F.familyParam (p k)) hN (F.norm_familyParam_lt (p k)))
      standardTriple fun z => A • f k z := hA ▸ ((hφ _).comp (he k).symm).gl_smul A
  have hf₀ : IsFibreMap (F.curve (F.familyParam 0) hN (F.norm_familyParam_lt 0))
      standardTriple fun z => A • f₀ z := hA ▸ (h₀.comp hγ.symm).gl_smul A
  have hwl : Tendsto (fun k => F.familyParam (p k)) atTop (𝓝 (F.familyParam 0)) := by
    rw [F.familyParam_eq (by simp)]
    refine ((F.paramEquiv.continuous.tendsto 0).comp H'.tendsto).congr' ?_
    filter_upwards [H'.tendsto.eventually F.eventually_familyParam] with k hk
    exact hk.symm
  have hopen : IsOpen {v : F.core | (v : C.carrier) ∈ F.testSet (3 / 2)} :=
    (F.isOpen_testSet (by norm_num)).preimage continuous_subtype_val
  have := ChartedSpace.locallyCompactSpace ℂ F.core
  obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds (hopen.mem_nhds (x := ⟨u, huc⟩) hu)
  have hun := IsFibreMap.tendstoUniformlyOn hwl hd hf₀ (.of_forall hf) hKc fun i hi =>
    hKt hi (.inr i) ⟨_, mem_closedBall_zero_iff.2
      ((Param.norm_mark_lt (F.norm_familyParam_lt 0) i).le.trans (by norm_num)), rfl⟩
  have hcont : ContinuousAt (fun v => coordinate (A • f₀ (F.ofCore _ (F.norm_familyParam_lt 0) v)))
      ⟨u, huc⟩ := ((mdifferentiableAt_coordinate (hf₀.mdifferentiable _)
        (hf₀.ofCore_ne_infty rfl hu)).continuousAt).comp (f := F.ofCore _ (F.norm_familyParam_lt 0))
          (F.model _ (F.norm_familyParam_lt 0)).isOpenEmbedding_inl.continuous.continuousAt
  have key : Tendsto (fun b : ℕ × F.core => f b.1 (F.ofCore _ (F.norm_familyParam_lt _) b.2))
      (atTop ×ˢ 𝓝 ⟨u, huc⟩) (𝓝 (φ₀ x)) := by
    have h1 := tendsto_comp_of_locally_uniform_limit (p := atTop ×ˢ 𝓝 (⟨u, huc⟩ : F.core)) hcont
      (F := fun b v => coordinate (A • f b.1 (F.ofCore _ (F.norm_familyParam_lt _) v))) tendsto_snd
      fun U hU => ⟨K, hK, tendsto_fst.eventually (hun U hU)⟩
    have h2 := (continuous_gl_smul A⁻¹).continuousAt.tendsto.comp
      ((OnePoint.continuous_coe.tendsto _).comp h1)
    rw [coe_coordinate (hf₀.ofCore_ne_infty rfl hu), inv_smul_smul] at h2
    have h3 : f₀ (F.ofCore _ (F.norm_familyParam_lt 0) ⟨u, huc⟩) = φ₀ x :=
      congrArg φ₀ (γ.toEquiv.symm_apply_eq.2 (hxu.trans (F.corePoint_eq _ huc)).symm)
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_snd.eventually (hopen.eventually_mem (x := ⟨u, huc⟩) hu)] with b hb
    exact (congrArg (A⁻¹ • ·) (coe_coordinate ((hf _).ofCore_ne_infty rfl hb))).trans
      (inv_smul_smul _ _)
  refine ⟨fun k => χ (ψ k), fun W hW => ?_⟩
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (key hW)
  obtain ⟨N, hN', hl'⟩ := hl x hx (F.ofCore _ (F.norm_familyParam_lt 0) ''
    ({v | Q v} ∩ {v | (v : C.carrier) ∈ F.testSet (3 / 2)})) (by
      rw [hxu, familyPoint, F.corePoint_eq _ huc]
      exact (F.model _ (F.norm_familyParam_lt 0)).isOpenEmbedding_inl.isOpenMap.image_mem_nhds
        (inter_mem hQ (hopen.mem_nhds hu)))
  have h4 := (hnχ.comp hψ).tendsto_atTop.eventually (hy N hN')
  rw [mem_map]
  filter_upwards [hP, hl', h4, H'.apply_corePoint] with k hk1 hk2 hk3 hk4
  obtain ⟨a, ha, hay⟩ := hk3
  obtain ⟨_, ⟨v, ⟨hv, hvt⟩, rfl⟩, hve⟩ := hk2 ha
  have h1 := hk4 v hvt
  rw [F.corePoint_eq _ v.2, F.corePoint_eq _ v.2] at h1
  have h2 : (e k).toEquiv.symm (F.ofCore _ (F.norm_familyParam_lt (p k)) v) =
      y (ns (χ (ψ k))) := (e k).toEquiv.symm_apply_eq.2 (h1.symm.trans (hve.trans (congrArg _ hay)))
  exact mem_preimage.2 (mem_of_eq_of_mem (congrArg (φ _) h2.symm) (hPQ hk1 hv))

end FixedMaps.StableMap.IsFibreMap

end GromovWitten
