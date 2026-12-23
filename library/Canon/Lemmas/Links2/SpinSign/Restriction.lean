/-
The sign of the framed links in a parallelizable open subset of a spin 3-manifold.
-/
import Canon.Lemmas.Links2.SpinSign.BandSign
import Canon.Lemmas.Links2.SpinSign.RigidSign
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenSpin
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Lemmas.Skein.OpensRestrict

/-!
# The sign of framed links in a parallelizable open subset

Let `V` be a connected open subset of a 3-manifold with a spin structure, and let `V` have a
parallelization.  The spin structure restricts to `V`, where its class is that of the spin structure
of the parallelization twisted by a character of the fundamental group.  So the sign of a framed
link in `V` is its frame sign for the parallelization times the value of the character.

## Main results

* `Published2.Links.FrameSign.isSpinSign_twist_iff`: the sign for a twisted spin structure.
* `Published2.Links.FrameSign.isLinkSign_val_iff`: the sign in an open subset.
* `Published2.Links.FrameSign.exists_isLinkSign_opens_iff`
-/

open Module Manifold TopologicalSpace FundamentalGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein.FrameSign FurtherNotions.SpinSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V : Opens M}

/-- The tangent vectors of an open subset, as tangent vectors of the manifold. -/
theorem tangentMap_val (v : TangentBundle I V) :
    tangentMap I I (Subtype.val : V → M) v = ⟨v.1, id (α := E) v.2⟩ := by
  rw [tangentMap, mfderiv_opens_subtype_val]
  rfl

/-- The tangent vectors of an open subset are different in the manifold. -/
theorem injective_tangentMap_val :
    Function.Injective (tangentMap I I (Subtype.val : V → M)) := fun v w h => by
  rw [tangentMap_val, tangentMap_val] at h
  obtain ⟨x, v⟩ := v
  obtain ⟨y, w⟩ := w
  obtain rfl : x = y := Subtype.ext (congrArg Bundle.TotalSpace.proj h)
  exact congrArg (Bundle.TotalSpace.mk x) (eq_of_heq (Bundle.TotalSpace.mk.inj h).2)

/-- The derivative of a band in an open subset, as a tangent vector of the manifold. -/
theorem tangentMap_val_mfderiv {β : ℝ × ℝ → V} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) (q w : ℝ × ℝ) :
    tangentMap I I (Subtype.val : V → M) ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) I β q w⟩ =
      ⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (β q : M)) q w⟩ := by
  have h1 : MDifferentiableAt I I (Subtype.val : V → M) (β q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  exact congrArg (Bundle.TotalSpace.mk (β q : M))
    (DFunLike.congr_fun (mfderiv_comp q h1 (hβ.mdifferentiableAt (by simp))) w).symm

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}

/-- The base point of a frame is that of each of its vectors. -/
theorem proj_eq_of_vector {p : OrientedFrameBundle o} {i : Fin (finrank ℝ E)}
    {v : TangentBundle I M} (h : p.1.2 i = v) : OrientedFrameBundle.proj p = v.1 :=
  congrArg Bundle.TotalSpace.proj ((OrientedFrameBundle.totalSpaceMk_vec p i).trans h)

section Connected

variable [ConnectedSpace M] {σ : SpinStructureB o p₀}

/-- **The sign for a twisted spin structure.**  When a spin structure is twisted by a character of
the fundamental group, the sign of a framed link is multiplied by the value of the character on the
link. -/
theorem isSpinSign_twist_iff [T2Space M]
    (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ) {L : Skein.FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hL : (L : Set M) = Skein.bandSet b) (ε : ℤˣ) :
    IsSpinSign (σ.twist α) b ε ↔ IsSpinSign σ b (ε * L.characterValue _ α) := by
  refine and_congr_right fun hb => exists_congr fun h => exists_congr fun φ => exists_congr fun g =>
    and_congr_right fun hφ => and_congr_right fun hg => ?_
  have hc : L.HasCores fun i => OrientedFrameBundle.proj.comp (φ i) :=
    ⟨b, hb, hL, fun i s => proj_eq_of_vector (hφ i s).1⟩
  have h1 : ∏ i, -(σ.twist α).1 (g i) = (∏ i, -σ.1 (g i)) * L.characterValue _ α := by
    rw [hc.characterValue_eq (fun i => (hg i).map OrientedFrameBundle.proj) α,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (neg_mul _ _).symm
  rw [h1, ← mul_inv_eq_iff_eq_mul, Int.units_inv_eq_self]

end Connected

variable {σ : RigidSpinStructure o}

/-- **The sign in an open subset.**  A framed link in an open subset of a 3-manifold with a spin
structure has the same sign for the restriction of the spin structure as in the manifold. -/
theorem isLinkSign_val_iff {n : ℕ} {b : Fin n → ℝ × ℝ → V} (ε : ℤˣ) :
    σ.IsLinkSign (fun i q => (b i q : M)) ε ↔
      (σ.comap (o.restrictOpens_preserves V) contMDiff_subtype_val).IsLinkSign b ε := by
  have hσ : ∀ φ : C(Circle, OrientedFrameBundle (o.restrictOpens V)),
      σ.toFun (circleLoop ((openFrames o V).comp φ)) =
        (σ.comap (o.restrictOpens_preserves V) contMDiff_subtype_val).toFun (circleLoop φ) :=
    fun φ => σ.transport.toFun_congr (circleLoop ((openFrames o V).comp φ))
      ((circleLoop φ).map (openFrames o V).continuous) fun _ => rfl
  constructor
  · rintro ⟨hb, h, φ, hφ, rfl⟩
    have hb' : Skein.IsBandFamily I b := hb.of_subtype_val
    have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
    choose φ' hφ' using fun i => exists_openFrames_eq (V := V) (φ i) fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact Set.mem_of_eq_of_mem (proj_eq_of_vector (hφ i t).1) (b i (t, 0)).2
    have hφφ' : ∀ i, (openFrames o V).comp (φ' i) = φ i := fun i => ContinuousMap.ext (hφ' i)
    refine ⟨hb', h, φ', fun i t => ⟨?_, ?_⟩, Finset.prod_congr rfl fun i _ => congrArg _ ?_⟩
    · refine injective_tangentMap_val (M := M) ?_
      rw [tangentMap_val_mfderiv (hb'.1 i), ← (hφ i t).1, ← hφ']
      rfl
    · refine injective_tangentMap_val (M := M) ?_
      rw [tangentMap_val_mfderiv (hb'.1 i), ← (hφ i t).2, ← hφ']
      rfl
    · rw [← hσ, hφφ']
  · rintro ⟨hb, h, φ, hφ, rfl⟩
    refine ⟨hb.subtype_val, h, fun i => (openFrames o V).comp (φ i), fun i t => ⟨?_, ?_⟩,
      Finset.prod_congr rfl fun i _ => congrArg _ (hσ (φ i)).symm⟩
    · rw [← tangentMap_val_mfderiv (hb.1 i), ← (hφ i t).1]
      rfl
    · rw [← tangentMap_val_mfderiv (hb.1 i), ← (hφ i t).2]
      rfl

variable (σ) in
/-- **The sign in a parallelizable open subset.**  For a connected open subset of a 3-manifold with
a spin structure and a parallelization of the subset there is a character of its fundamental group
such that the sign of every framed link in the subset is the frame sign for the parallelization
times the value of the character. -/
theorem exists_isLinkSign_opens_iff [T2Space M] [ConnectedSpace V]
    {τ : TangentBundle I V → Fin 3 → ℝ} (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) :
    ∃ (x : V) (α : FundamentalGroup V x →* ℤˣ), ∀ (L : Skein.FramedLink I V) {n : ℕ}
      {b : Fin n → ℝ × ℝ → V}, Skein.IsBandFamily I b → (L : Set V) = Skein.bandSet b → ∀ ε,
        σ.IsLinkSign (fun i q => (b i q : M)) ε ↔ ε = L.frameSign I τ * L.characterValue x α := by
  obtain ⟨x⟩ : Nonempty V := inferInstance
  obtain ⟨p, -⟩ := OrientedFrameBundle.exists_proj_eq (o.restrictOpens V) (h ▸ three_pos) x
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq (parallelSpin hτ h p)
    ((σ.comap (o.restrictOpens_preserves V) contMDiff_subtype_val).spinStructure p)
  refine ⟨OrientedFrameBundle.proj p, α, fun L n b hb hL ε => ?_⟩
  rw [isLinkSign_val_iff, RigidSpinStructure.isLinkSign_iff_isSpinSign p, ← hα,
    isSpinSign_twist_iff α hL, isSpinSign_frameSign_iff hτ h p hb hL, ← eq_mul_inv_iff_mul_eq,
    Int.units_inv_eq_self]

end Published2.Links.FrameSign
