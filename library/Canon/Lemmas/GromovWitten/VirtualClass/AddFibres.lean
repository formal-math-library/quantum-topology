/-
The fibres of converging maps over further points, as marked points of their domains.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AdaptedDiscs
import Canon.Lemmas.GromovWitten.VirtualClass.AddMarksModel
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters
import Canon.Lemmas.GromovWitten.VirtualClass.NearbyFibre
import Canon.Lemmas.GromovWitten.VirtualClass.NodalConvergence

/-!
# Adding the fibres over other points

Let stable curves, marked by the fibres of maps to the sphere over three points, converge.  Then
they do so with the fibres over three other points as further marked points.  For they are model
curves `D(w)` with `w` tending to `0`, on which the maps converge, and so do their fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreMap.exists_tendsto_addMarks`: the marked curves converge.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.exists_isNodalLimit`: a subsequence converges by maps
  of the curves that carry fibres to fibres.
-/

open Filter Function Module OnePoint Set Topology StableMappingClass.Moduli
open StableMappingClass.Moduli.CoverDiscs Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {q q' : Fin 3 → OnePoint ℂ} {C : StableNodalCurve g (n + 3 * d)}
  {φ₀ : C.carrier → OnePoint ℂ} {x : Fin (3 * d) → C.carrier} {α : Type*} {l : Filter α}
  {D : α → StableNodalCurve g (n + 3 * d)} {φ : ∀ a, (D a).carrier → OnePoint ℂ}
  {p : α → Fin 3 → OnePoint ℂ}

/-- The case of curves marked by the fibres over `∞`, `0` and `1`. -/
theorem IsFibreMap.exists_tendsto_addMarks_standardTriple (hd : 0 < d)
    (h₀ : IsFibreMap C standardTriple φ₀)
    (hx : Injective x) (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)
    (hφx : ∀ i, φ₀ ⁻¹' {q' i} = range fun j => x (finProdFinEquiv (i, j)))
    (hφ : ∀ᶠ a in l, IsFibreMap (D a) standardTriple (φ a))
    (hD : Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (.mk C)))
    (hp : Tendsto p l (𝓝 q')) :
    ∃ (y : ∀ a, Fin (3 * d) → (D a).carrier) (E : α → StableNodalCurve g (n + 3 * d + 3 * d)),
      (∀ᶠ a in l, (∃ hy hs, E a = (D a).addMarks (y a) hy hs) ∧
        ∀ i, φ a ⁻¹' {p a i} = range fun j => y a (finProdFinEquiv (i, j))) ∧
      Tendsto (fun a => StableNodalCurve.Moduli.mk (E a)) l (𝓝 (.mk (C.addMarks x hx hs))) := by
  -- model curves with the new fibres off the discs
  obtain ⟨F, f₀, P, r, hF, hf0, hmany, hxF⟩ := exists_coverDiscs_off C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
    (finite_range x) (disjoint_left.2 (forall_mem_range.2 hs))
  have hN : ∃ f P r, F.Normalises f P r := ⟨f₀, P, r, hF⟩
  have hxt (k) : x k ∈ F.testSet (3 / 2) := fun s h => hxF _ ⟨k, rfl⟩ s
    (image_mono (Metric.closedBall_subset_closedBall (by norm_num)) h)
  have hxc (k) : x k ∈ F.core := F.testSet_subset_core (by norm_num) (hxt k)
  obtain ⟨ψ, hψ, hψ'⟩ := (isModelCurve_curve hN F.norm_zero_lt).exists_nodalIso F.isModelCurve_base
  have hψx (k) : ψ.toEquiv.symm (x k) = F.ofCore 0 F.norm_zero_lt ⟨x k, hxc k⟩ :=
    ψ.toEquiv.symm_apply_eq.2 ((hψ' _).trans (F.baseHomeomorph_ofCore ⟨x k, hxc k⟩)).symm
  have hfib (i) : φ₀ ∘ ψ.toEquiv ⁻¹' {q' i} =
      range fun j => ψ.toEquiv.symm (x (finProdFinEquiv (i, j))) := by
    rw [preimage_comp, hφx, ← Equiv.image_symm_eq_preimage, ← range_comp]
    rfl
  obtain ⟨w, hw, hlim, hiso⟩ := exists_tendsto_param_of_normalises hF hf0 hmany hD
  have hex : ∀ᶠ a in l, ∃ ψ : F.Carrier (w a) (hw a) → OnePoint ℂ,
      IsFibreMap (F.curve (w a) hN (hw a)) standardTriple ψ ∧
        ∃ e, IsNodalIso (F.curve (w a) hN (hw a)) (D a) e ∧ ψ = φ a ∘ e.toEquiv := by
    filter_upwards [hφ, hiso] with a h ⟨e, he⟩ using ⟨_, h.comp he, e, he, rfl⟩
  obtain ⟨φF, hφF⟩ := Filter.skolem.1 hex
  obtain ⟨y, hy, hyφ⟩ := exists_tendsto_fibres hd.ne' rfl (hφF.mono fun a h => h.1) (h₀.comp hψ)
    (fun K hK hKt => IsFibreMap.tendstoUniformlyOn hlim hd (h₀.comp hψ)
      (hφF.mono fun a h => h.1) hK fun i hi =>
        hKt _ hi (.inr i) ⟨_, Metric.mem_closedBall_self (by norm_num), rfl⟩)
    (x := fun k => ⟨x k, hxc k⟩) (fun k k' h => hx (congrArg Subtype.val h)) hxt
    (fun i => (hfib i).trans (congrArg range (funext fun j => hψx _))) hp
  have hE : ∀ᶠ a in l, ∃ yE : (Fin (3 * d) → (D a).carrier) ×
      StableNodalCurve g (n + 3 * d + 3 * d),
      ((∃ hy hs, yE.2 = (D a).addMarks yE.1 hy hs) ∧
        ∀ i, φ a ⁻¹' {p a i} = range fun j => yE.1 (finProdFinEquiv (i, j))) ∧
          ∃ hy hs, Isomorphic ((F.curve (w a) hN (hw a)).addMarks
            (fun k => F.ofCore (w a) (hw a) (y a k)) hy hs) yE.2 := by
    filter_upwards [hφF, hyφ] with a ⟨_, e, he, hφe⟩ ⟨h1, h2, h3⟩
    have hya : Injective fun k => F.ofCore (w a) (hw a) (y a k) :=
      (F.model (w a) (hw a)).inl_injective.comp h1
    have hs' : ∀ k, e.toEquiv (F.ofCore (w a) (hw a) (y a k)) ∉
        (D a).branchSet ∪ range (D a).mark := fun k h =>
      ofCore_notMem_special F (hw a) hN (h2 k) (y a k).2
        (e.toEquiv.injective.mem_set_image.1 (he.image_special.superset h))
    have hy' : Injective fun k => e.toEquiv (F.ofCore (w a) (hw a) (y a k)) :=
      e.toEquiv.injective.comp hya
    refine ⟨(_, (D a).addMarks _ hy' hs'), ⟨⟨hy', hs', rfl⟩, fun i => ?_⟩,
      exists_isomorphic_addMarks (D' := (D a).addMarks _ hy' hs')
        (y := fun k => F.ofCore (w a) (hw a) (y a k)) he.1
        (fun i => (he.2 i).symm.trans ((D a).mark_addMarks_castAdd _ hy' hs' i).symm)
        fun j => ((D a).mark_addMarks_natAdd _ hy' hs' j).symm⟩
    have h4 := h3 i
    rw [hφe] at h4
    exact Set.ext (e.toEquiv.surjective.forall.2 fun z => (Set.ext_iff.1 h4 z).trans
      (exists_congr fun j => e.toEquiv.injective.eq_iff.symm))
  have : Nonempty (StableNodalCurve g (n + 3 * d + 3 * d)) := ⟨C.addMarks x hx hs⟩
  have hne (a) : Nonempty (D a).carrier := ⟨(D a).mark ⟨0, by omega⟩⟩
  obtain ⟨yE, hyE⟩ := Filter.skolem.1 hE
  exact ⟨fun a => (yE a).1, fun a => (yE a).2, hyE.mono fun a h => h.1,
    F.tendsto_mk_addMarks hN hw hlim hx hs hxt
      (fun k => (continuous_subtype_val.tendsto _).comp (hy k)) (hyE.mono fun a h => h.2)⟩

/-- **The fibres over other points as further marks.**  Let the curves `D a`, marked by the fibres
of maps `φ a` over the points `q i`, converge to `C`, and let the fibres of its map over the points
`q' i` consist of points `x k` that are not special.  Then the curves with the fibres of `φ a` over
points `p a i` near `q' i` as further marks converge to `C` with the further marks `x k`. -/
theorem IsFibreMap.exists_tendsto_addMarks (hq : Injective q) (hd : 0 < d) (h₀ : IsFibreMap C q φ₀)
    (hx : Injective x) (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)
    (hφx : ∀ i, φ₀ ⁻¹' {q' i} = range fun j => x (finProdFinEquiv (i, j)))
    (hφ : ∀ᶠ a in l, IsFibreMap (D a) q (φ a))
    (hD : Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (.mk C)))
    (hp : Tendsto p l (𝓝 q')) :
    ∃ (y : ∀ a, Fin (3 * d) → (D a).carrier) (E : α → StableNodalCurve g (n + 3 * d + 3 * d)),
      (∀ᶠ a in l, (∃ hy hs, E a = (D a).addMarks (y a) hy hs) ∧
        ∀ i, φ a ⁻¹' {p a i} = range fun j => y a (finProdFinEquiv (i, j))) ∧
      Tendsto (fun a => StableNodalCurve.Moduli.mk (E a)) l (𝓝 (.mk (C.addMarks x hx hs))) := by
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl_smul_eq hq
  have hA : A • q = standardTriple := by
    funext i
    fin_cases i
    exacts [hA0, hA1, hA2]
  have hpre {Y : Type _} (ψ : Y → OnePoint ℂ) (r) : (fun y => A • ψ y) ⁻¹' {A • r} = ψ ⁻¹' {r} :=
    Set.ext fun _ => smul_left_cancel_iff A
  obtain ⟨y, E, hyE, hE⟩ := IsFibreMap.exists_tendsto_addMarks_standardTriple
    (p := fun a => A • p a) (q' := A • q') hd (hA ▸ h₀.gl_smul A) hx hs
      (fun i => (hpre φ₀ (q' i)).trans (hφx i))
    (hφ.mono fun a h => hA ▸ h.gl_smul A) hD (tendsto_pi_nhds.2 fun i =>
      ((continuous_gl_smul A).tendsto _).comp (tendsto_pi_nhds.1 hp i))
  exact ⟨y, E, hyE.mono fun a h => ⟨h.1, fun i => (hpre _ _).symm.trans (h.2 i)⟩, hE⟩

/-- **Fibres follow the curves.**  Let the curves `D k`, marked by the fibres of maps `φ k` over the
points `q i`, converge to `C`.  Along a subsequence they do so by maps `h k` that carry marked
points to marked points and the fibres of the map of `C` over other points `q' i` to those of the
maps `φ k` over points `p k i` that tend to them. -/
theorem IsFibreMap.exists_isNodalLimit {D : ℕ → StableNodalCurve g (n + 3 * d)}
    {φ : ∀ k, (D k).carrier → OnePoint ℂ} {p : ℕ → Fin 3 → OnePoint ℂ}
    (hq : Injective q) (hd : 0 < d) (h₀ : IsFibreMap C q φ₀)
    (hx : Injective x) (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)
    (hφx : ∀ i, φ₀ ⁻¹' {q' i} = range fun j => x (finProdFinEquiv (i, j)))
    (hφ : ∀ k, IsFibreMap (D k) q (φ k))
    (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop (𝓝 (.mk C)))
    (hp : Tendsto p atTop (𝓝 q')) :
    ∃ (χ : ℕ → ℕ) (h : ∀ k, C.carrier → (D (χ k)).carrier), StrictMono χ ∧
      IsNodalLimit (toNodalCurve C) (fun k => toNodalCurve (D (χ k))) h ∧
      (∀ k i, h k (C.mark i) = (D (χ k)).mark i) ∧
      ∀ k, Injective (fun j => h k (x j)) ∧
        (∀ j, h k (x j) ∉ (D (χ k)).branchSet ∪ range (D (χ k)).mark) ∧
        ∀ i, φ (χ k) ⁻¹' {p (χ k) i} = range fun j => h k (x (finProdFinEquiv (i, j))) := by
  obtain ⟨y, E, hyE, hE⟩ := h₀.exists_tendsto_addMarks hq hd hx hs hφx (.of_forall hφ) hD hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hyE
  have hN' k := hN (k + N) (Nat.le_add_left N k)
  choose hy hs' hE' using fun k => (hN' k).1
  have h1 := hE.comp (tendsto_add_atTop_nat N)
  obtain ⟨χ, hχ, h, H, hm⟩ := GromovWitten.exists_isNodalLimit
    (h1.congr fun k => congrArg StableNodalCurve.Moduli.mk (hE' k))
  have h2 k j : h k (x j) = y (χ k + N) j := by
    have h3 := hm k (Fin.natAdd _ j)
    rwa [StableNodalCurve.mark_addMarks_natAdd, StableNodalCurve.mark_addMarks_natAdd] at h3
  refine ⟨fun k => χ k + N, h, fun a b hab => Nat.add_lt_add_right (hχ hab) N, H, fun k i => ?_,
    fun k => ?_⟩
  · have h3 := hm k (Fin.castAdd _ i)
    rwa [StableNodalCurve.mark_addMarks_castAdd, StableNodalCurve.mark_addMarks_castAdd] at h3
  · simp only [h2]
    exact ⟨hy _, hs' _, (hN' _).2⟩

end GromovWitten.FixedMaps.StableMap
