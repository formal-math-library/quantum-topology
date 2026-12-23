/-
The part of a saddle over its window is contractible.
-/
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleContractible
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleSides

/-!
# The window of a saddle

In the coordinates of the square and the time, the part of a saddle over its window is the surface
of its profile.  Time runs forwards or backwards, so that the curve runs through first and is cut
afterwards, and so this part is contractible.

## Main results

* `FurtherNotions.HaydenSundberg.IsSaddleAt.nonempty_homeomorph`;
* `FurtherNotions.HaydenSundberg.IsSaddleAt.isCompact_saddlePiece`;
* `FurtherNotions.HaydenSundberg.IsSaddleAt.contractibleSpace_window`.
-/

noncomputable section

open Diagram Knot Set
open Knot.SeifertAlgorithm (lift vertProj_lift lift_apply_two lift_vertProj)
open scoped Manifold

namespace FurtherNotions.HaydenSundberg

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- **The part over the window in coordinates.**  It is the surface of the profile, which is compact
and inside locally a disc; the time may be read after an involution. -/
theorem IsSaddleAt.nonempty_homeomorph (hs : IsSaddleAt E e h τ γ) {σ : ℝ → ℝ}
    (hσc : Continuous σ) (hσσ : ∀ t, σ (σ t) = t) (hσI : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1) :
    IsCompact (saddlePiece fun y => γ y.1 (σ y.2)) ∧ HasInnerDiscs (fun y => γ y.1 (σ y.2)) ∧
      Nonempty (↥(E.surface ∩ {p | p.1 ∈ vertCylinder (e '' unitSquare)}) ≃ₜ
        saddlePiece fun y => γ y.1 (σ y.2)) := by
  obtain ⟨-, -, -, hin, hlt, -⟩ := hs
  have he : Continuous e := e.toAffineMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toAffineMap.continuous_of_finiteDimensional
  let W : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | p.1 ∈ vertCylinder (e '' unitSquare)}
  let c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 2) := fun a => e.symm (vertProj a.1)
  let κ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × ℝ × ℝ := fun a => (c a 0, c a 1, σ a.2)
  let w : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun m =>
    (lift (e !₂[m.1, m.2.1]) h, σ m.2.2)
  let Γ : ℝ × ℝ → ℝ := fun y => γ y.1 (σ y.2)
  have hκ : Continuous κ := by
    have hc : Continuous c := he'.comp (continuous_vertProj.comp continuous_fst)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc).prodMk
        (hσc.comp continuous_snd))
  have hw : Continuous w := by
    refine ((continuous_lift h).comp (he.comp ?_)).prodMk (by fun_prop)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
  have hκw : ∀ m, κ (w m) = m := fun m => by
    simp only [κ, w, c, vertProj_lift, e.symm_apply_apply, hσσ]
    rfl
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ unitSquare ↔
      z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1 := fun z => and_congr abs_le abs_le
  have hEW : ∀ a ∈ E.surface ∩ W, κ a ∈ saddlePiece Γ ∧ w (κ a) = a := by
    rintro a ⟨⟨ha, ht⟩, z, hz, hza⟩
    obtain ⟨hh, z', hz', h0⟩ := (hin a.2 ht a.1 ⟨z, hz, hza⟩).1 ha
    obtain rfl : z = z' := e.injective (hza.trans hz'.symm)
    have hc : c a = z := by simp only [c, ← hza, e.symm_apply_apply]
    refine ⟨⟨⟨?_, hσI _ ht⟩, ?_⟩, Prod.ext ?_ (hσσ _)⟩
    · show c a 1 ∈ _
      rw [hc]
      exact ((hsq z).1 hz).2
    · simp only [κ, Γ, hσσ, hc, h0]
    · have : (!₂[c a 0, c a 1] : EuclideanSpace ℝ (Fin 2)) = z := by
        rw [hc]; ext i; fin_cases i <;> rfl
      simp only [w, κ, this, hza, ← hh, lift_vertProj]
  have hwE : ∀ m ∈ saddlePiece Γ, w m ∈ E.surface ∩ W := by
    rintro ⟨p, q, t⟩ ⟨⟨hq, ht⟩, h0⟩
    have h0 : p ^ 2 = γ q (σ t) := h0
    have hz : (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := by
      refine (hsq _).2 ⟨?_, hq⟩
      show p ∈ _
      rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one, h0]
      exact (hlt _ (hσI t ht) q hq).le
    have hv : (w (p, q, t)).1 ∈ vertCylinder (e '' unitSquare) := ⟨_, hz, (vertProj_lift _ _).symm⟩
    exact ⟨⟨(hin _ (hσI t ht) _ hv).2 ⟨lift_apply_two _ _, _, (vertProj_lift _ _).symm, h0⟩,
      hσI t ht⟩, hv⟩
  have hW : IsClosed W := by
    have : W = c ⁻¹' unitSquare := by
      ext a
      exact ⟨fun ⟨z, hz, hp⟩ => by rw [mem_preimage]; simpa only [c, ← hp, e.symm_apply_apply],
        fun hp => ⟨_, hp, e.apply_symm_apply _⟩⟩
    rw [this]
    refine IsClosed.preimage (he'.comp (continuous_vertProj.comp continuous_fst)) ?_
    rw [show unitSquare = {z | |z 0| ≤ 1} ∩ {z | |z 1| ≤ 1} from rfl]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have him : κ '' (E.surface ∩ W) = saddlePiece Γ :=
    Subset.antisymm (image_subset_iff.2 fun a ha => (hEW a ha).1) fun m hm =>
      ⟨w m, hwE m hm, hκw m⟩
  refine ⟨him ▸ (E.isCompact'.inter_right hW).image hκ, fun m hm hm' => ?_, ⟨?_⟩⟩
  swap
  · exact
      { toFun := fun a => ⟨κ a, (hEW a a.2).1⟩
        invFun := fun m => ⟨w m, hwE m m.2⟩
        left_inv := fun a => Subtype.ext (hEW a a.2).2
        right_inv := fun m => Subtype.ext (hκw m)
        continuous_toFun := (hκ.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hw.comp continuous_subtype_val).subtype_mk _ }
  -- a disc of the cobordism, inside the window
  let N : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    κ ⁻¹' Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hN : IsOpen N := (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage hκ
  have hNW : ∀ a ∈ E.carrier, a ∈ N → a ∈ E.surface ∩ W := fun a ha haN => by
    have ht := hσI _ (Ioo_subset_Icc_self haN.2.2)
    simp only [κ, hσσ] at ht
    exact ⟨⟨ha, ht⟩, c a, (hsq _).2 ⟨Ioo_subset_Icc_self haN.1, Ioo_subset_Icc_self haN.2.1⟩,
      e.apply_symm_apply _⟩
  have hmN : w m ∈ N := by
    refine ⟨?_, ?_⟩ <;> rw [hκw]
    · rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, hm.2]
      exact hlt _ (hσI _ hm.1.2) _ hm.1.1
    · exact hm'
  obtain ⟨V, φ, ⟨hV, hφ, hinj, hU, -⟩, v, hv, hvm⟩ := E.exists_chart' _ (hwE m hm).1.1
  have hV' : IsOpen (V ∩ φ ⁻¹' N) := hφ.continuousOn.isOpen_inter_preimage hV hN
  have hφE : ∀ v ∈ V, φ v ∈ E.carrier := fun v hv => by
    obtain ⟨U, -, hU⟩ := hU V subset_rfl hV
    exact (hU.subset (mem_image_of_mem φ hv)).1
  refine ⟨V ∩ φ ⁻¹' N, κ ∘ φ, hV', hκ.comp_continuousOn (hφ.continuousOn.mono inter_subset_left),
    fun a ha b hb hab => hinj ha.1 hb.1 ?_, fun V' hVV hVo => ?_, v,
    ⟨hv, by rwa [mem_preimage, hvm]⟩,
    (congrArg κ hvm).trans (hκw m)⟩
  · rw [← (hEW _ (hNW _ (hφE a ha.1) ha.2)).2, ← (hEW _ (hNW _ (hφE b hb.1) hb.2)).2]
    exact congrArg w hab
  · obtain ⟨U, hUo, hVU⟩ := hU V' (hVV.trans inter_subset_left) hVo
    refine ⟨w ⁻¹' (U ∩ N), (hUo.inter hN).preimage hw, ?_⟩
    ext m'
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 := hEW _ (hNW _ (hφE v (hVV hv).1) (hVV hv).2)
      refine ⟨h1.1, ?_⟩
      rw [mem_preimage, Function.comp_apply, h1.2]
      exact ⟨(hVU.subset (mem_image_of_mem φ hv)).2, (hVV hv).2⟩
    · rintro ⟨hm', hmU⟩
      obtain ⟨v, hv, hvm⟩ := hVU.superset ⟨(hwE m' hm').1.1, hmU.1⟩
      exact ⟨v, hv, (congrArg κ hvm).trans (hκw m')⟩

/-- The profile gives a compact surface. -/
theorem IsSaddleAt.isCompact_saddlePiece (hs : IsSaddleAt E e h τ γ) :
    IsCompact (saddlePiece fun y => γ y.1 y.2) :=
  (hs.nonempty_homeomorph continuous_id (fun _ => rfl) fun _ => id).1

/-- **The part of a saddle over its window is contractible.** -/
theorem IsSaddleAt.contractibleSpace_window (hs : IsSaddleAt E e h τ γ) :
    ContractibleSpace ↥(E.surface ∩ {p | p.1 ∈ vertCylinder (e '' unitSquare)}) := by
  have hside : ∀ δ : ℝ, δ = 1 ∨ δ = -1 → ∀ t ∈ Icc (0 : ℝ) 1, 0 < γ δ t := fun δ hδ t ht =>
    (hs.side_eq hδ ht).symm ▸ hs.side_pos hδ
  obtain ⟨hτ0, hτ1, -, -, -, hp⟩ := id hs
  -- time runs forwards or backwards, so that the curve runs through first
  obtain ⟨σ, hσc, hσσ, hσI, hσo, hthrough, hcut⟩ : ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t, σ (σ t) = t) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 → σ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ∈ Ioo (0 : ℝ) 1 → σ t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ico 0 (σ τ), IsThroughProfile fun q => γ q (σ t)) ∧
      ∀ t ∈ Ioc (σ τ) 1, IsCutProfile fun q => γ q (σ t) := by
    rcases hp with hp | hp
    · exact ⟨id, continuous_id, fun _ => rfl, fun _ => id, fun _ => id,
        fun t ht => (hp t ⟨ht.1, ht.2.le.trans hτ1.le⟩).1 ht.2,
        fun t ht => (hp t ⟨hτ0.le.trans ht.1.le, ht.2⟩).2 ht.1⟩
    · exact ⟨fun t => 1 - t, by fun_prop, fun t => by ring,
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun t ht => (hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 (by linarith [ht.2]),
        fun t ht => (hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 (by linarith [ht.1])⟩
  obtain ⟨hc, hd, ⟨φ⟩⟩ := hs.nonempty_homeomorph hσc hσσ hσI
  have := IsSaddleSurface.contractibleSpace
    { mem := hσo τ ⟨hτ0, hτ1⟩
      isCompact := hc
      hasInnerDiscs := hd
      through := hthrough
      cut := hcut
      side := by
        simp only [hσσ]
        exact ⟨hside _ (.inr rfl) τ ⟨hτ0.le, hτ1.le⟩, hside _ (.inl rfl) τ ⟨hτ0.le, hτ1.le⟩⟩ }
  exact φ.contractibleSpace

end FurtherNotions.HaydenSundberg

end
