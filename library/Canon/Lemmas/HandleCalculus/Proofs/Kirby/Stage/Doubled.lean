/-
Diagrams with the ovals over both columns.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Site
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Discs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Unlink
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Columns erased

In the level over both columns tubes which cross the walls of one column in stages erase, with the
circles of that column, from the diagram read there.  So tubes in the left part draw the same
diagram over one column as over both with such ovals, and over both the diagram of tubes on the
right does not depend on ovals crossing the left walls.

## Main results

* `HandleCalculus.Calculus.areMoveRelated_erased`: one column of pairs is erased.
* `HandleCalculus.Calculus.areMoveRelated_doubled`
* `HandleCalculus.Calculus.areReadRelated_of_crosses_left`
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree SpatialFramedLink toSphereThree unitPoint)
open Kirby (secondCoord)
open HandleCalculus.Cerf (IsCores)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k d n : ℕ} {c : Fin n → ℂ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier}

section Erasing

variable {σ : Fin n → ℝ × ℂ → Y.carrier}

/-- The point of a circle lies over its centre. -/
theorem IsColumnLevel.planeCoord_link (h : IsColumnLevel k c Y j A ψ σ α β m) (i : Fin n)
    (t : ℝ) : planeCoord A ((spatialLink (roundFramedLink h.circles)).toLink i t) = c i := by
  show (1 / 2 : ℝ) • secondCoord
    (A.symm (Knot.stereoInv (roundTube A (unitCentre c) _ i ((2 * Real.pi)⁻¹ * t, 0)) : E4)) = _
  rw [← Knot.toSphereThree_eq_stereoInv, h.circles.toSphereThree_roundTube, A.symm_apply_apply,
    Kirby.secondCoord_overDisc, Cerf.squash_zero, smul_zero, add_zero, unitCentre,
    smul_inv_smul₀ (by norm_num)]

/-- The diagram read over round circles with the dots on them is one. -/
theorem IsColumnLevel.isDottable_readPair (h : IsColumnLevel k c Y j A ψ σ α β m)
    {T : Fin d → ℝ × ℂ → Y.carrier} (hr : IsReadable (roundFramedLink h.circles) ψ T) :
    IsDottable (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr)) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have e : i = Fin.castAdd _ (⟨i.val, hi⟩ : Fin (roundFramedLink h.circles).numComponents) :=
      Fin.ext rfl
    rw [e]
    exact (SpatialFramedLink.framingNumber_join_left (isApart_readLink h.gluing hr) _).trans
      (framingNumber_roundFramedLink h.circles _)
  · obtain ⟨Δ, hΔ⟩ := exists_discs_of_sublink_eq (exists_discs_roundFramedLink h.circles)
      (L' := (spatialLink (readPair h.gluing hr)).toLink) (Fin.castAddEmb _)
      (Knot.Link.ext fun i t => congrArg Knot.stereoInv (congrFun
        (SpatialFramedLink.join_curve_left (isApart_readLink h.gluing hr) i) _))
    exact ⟨Δ, fun i hi => hΔ.1 i ⟨⟨i.val, hi⟩, trivial, Fin.ext rfl⟩, fun i hi i' hi' =>
      hΔ.2 i ⟨⟨i.val, hi⟩, trivial, Fin.ext rfl⟩ i' ⟨⟨i'.val, hi'⟩, trivial, Fin.ext rfl⟩⟩

/-- A curve of the link read lies off the circles over the core of its tube. -/
theorem IsColumnLevel.readPair_curve (h : IsColumnLevel k c Y j A ψ σ α β m)
    {T : Fin d → ℝ × ℂ → Y.carrier} (hr : IsReadable (roundFramedLink h.circles) ψ T) (i : Fin d)
    (t : ℝ) : (spatialLink (readPair h.gluing hr)).toLink (Fin.natAdd n i) t ∉
        (roundFramedLink h.circles).toLink.sphereImage ∧
      ψ ((spatialLink (readPair h.gluing hr)).toLink (Fin.natAdd n i) t) = T i (t, 0) := by
  have e : (spatialLink (readPair h.gluing hr)).toLink (Fin.natAdd n i) t =
      toSphereThree (spaceLift (roundFramedLink h.circles) ψ (T i (t, 0))) := by
    rw [Knot.toSphereThree_eq_stereoInv]
    refine (congrArg Knot.stereoInv (congrFun
      (SpatialFramedLink.join_curve_right (isApart_readLink h.gluing hr) i) _)).trans ?_
    show Knot.stereoInv (spaceLift _ ψ (T i (2 * Real.pi * ((2 * Real.pi)⁻¹ * t), 0))) = _
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  obtain ⟨h1, h2⟩ := spaceLift_mem (hr.mem i t)
  rw [e]
  exact ⟨fun hm => h1 (Canon.toSphereThree_injective.mem_set_image.1 hm), h2⟩

/-- **One column of pairs is erased.** -/
theorem areMoveRelated_erased (h : IsColumnLevel k c Y j A ψ σ α β m)
    (hc : ∀ i, ∃ a l', |a| = (1 / 8 : ℝ) ∧ c i = ⟨a, rowHeight k l'⟩) {e : ℝ}
    (he : e = 1 ∨ e = -1) {a : Fin k → Fin n} (ha : ∀ l, c (a l) = ⟨e / 8, rowHeight k l⟩)
    {T : Fin d → ℝ × ℂ → Y.carrier} {b : Fin k → ℝ × ℂ → Y.carrier}
    (hT : ∀ i s l, secondCoord (j (T i (s, 0))) ∉ sideSegment k e l) {π : Equiv.Perm (Fin k)}
    {P : Set (Fin k)}
    (hb : CrossesInStages (planeHeight j) (fun l => {y | secondCoord (j y) ∈ sideSegment k e l})
      π P b)
    (hr : IsReadable (roundFramedLink h.circles) ψ (Fin.append T b)) {n' : ℕ}
    (ι₀ : Fin n' ↪ Fin n) (hι₀ : range ι₀ = (range a)ᶜ) :
    AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
      ((readPair h.gluing hr).selectComponents (sumEmbedding ι₀ (Fin.castAddEmb k)))
      (sumEmbedding ι₀ (Fin.castAddEmb k) ⁻¹' pairDots (isApart_readLink h.gluing hr)) := by
  classical
  have hd := h.isDottable_readPair hr
  refine ⟨iff_of_true hd (hd.selectComponents _), fun _ _ => ?_⟩
  have hainj : Injective a := fun l l' hl => by
    have h1 := congrArg Complex.im ((ha l).symm.trans ((congrArg c hl).trans (ha l')))
    by_contra hne
    have h2 := rowGap_le_abs_sub hne
    rw [show rowHeight k l = rowHeight k l' from h1, sub_self, abs_zero] at h2
    linarith [(rowGap_mem k).1]
  choose Δ hΔ hΔiff using fun l => exists_sideDisc h he (ha l)
  let f : Fin k → ℕ := fun l => if l ∈ P then 1 else 0
  let srt : Equiv.Perm (Fin k) := Tuple.sort f
  have hsrt : Monotone (f ∘ srt) := Tuple.monotone_sort f
  set U := readPair h.gluing hr with hU
  let dot : Fin k → Fin U.numComponents := fun x => Fin.castAdd (d + k) (a (π (srt x)))
  let oval : Fin k → Fin U.numComponents := fun x => Fin.natAdd n (Fin.natAdd d (srt x))
  have hdisc : ∀ x, IsSpanningDisc (spatialLink U).toLink (dot x) (Δ (π (srt x))) := fun x =>
    ⟨(hΔ _).1, (hΔ _).2.1, (hΔ _).2.2.1, fun t => ((hΔ _).2.2.2 t).trans (congrArg Knot.stereoInv
      (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink h.gluing hr) _) _).symm)⟩
  have hinj : Injective (Sum.elim dot oval) := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (srt.injective (π.injective (hainj (Fin.castAdd_injective _ _ hxy))))
    · have h1 : (a (π (srt x))).val = n + (d + (srt y).val) := congrArg Fin.val hxy
      have h2 := (a (π (srt x))).isLt
      omega
    · have h1 : n + (d + (srt x).val) = (a (π (srt y))).val := congrArg Fin.val hxy
      have h2 := (a (π (srt y))).isLt
      omega
    · exact congrArg Sum.inr
        (srt.injective (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ hxy)))
  refine moveEquivalent_selectComponents hd dot oval hinj
    (fun x => show (Fin.castAdd (d + k) (a (π (srt x)))).val < n from (a (π (srt x))).isLt)
    (fun x hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _))) (fun x => Δ (π (srt x))) hdisc
    (fun x z hza hzb hlater t hmem => ?_) (fun x => ?_)
    (sumEmbedding ι₀ (Fin.castAddEmb k)) ?_
  · induction z using Fin.addCases with
    | left i =>
      have hne : i ≠ a (π (srt x)) := fun hi => hza (congrArg (Fin.castAdd (d + k)) hi)
      have h1 : (spatialLink U).toLink (Fin.castAdd (d + k) i) t =
          (spatialLink (roundFramedLink h.circles)).toLink i t := congrArg Knot.stereoInv
        (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink h.gluing hr) i) _)
      have hm : c i ∈ sideSegment k e (π (srt x)) :=
        (congrArg (· ∈ sideSegment k e (π (srt x)))
          ((congrArg (planeCoord A) h1).trans (h.planeCoord_link i t))).mp ((hΔiff _ _).1 hmem)
      have h2 := h.lt_norm_sub_of_mem_sideSegment hc he (ha _) hm hne
      rw [sub_self, norm_zero] at h2
      linarith [(holeRadius_mem k).1]
    | right i =>
      obtain ⟨h1, h2⟩ := h.readPair_curve hr i t
      have hm : secondCoord (j (Fin.append T b i (t, 0))) ∈ sideSegment k e (π (srt x)) :=
        (congrArg (fun y => secondCoord (j y) ∈ sideSegment k e (π (srt x))) h2).mp
          ((h.mem_sideSegment_iff hc he (ha _) h1).2 ((hΔiff _ _).1 hmem))
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left] at hm
        exact hT i t _ hm
      | right l =>
        rw [Fin.append_right] at hm
        have hne : srt x ≠ l := fun hl =>
          hzb (congrArg (fun x => Fin.natAdd n (Fin.natAdd d x)) hl.symm)
        refine hb.2 (srt x) l hne ?_ t hm
        have hlt : srt.symm l ≤ x := not_lt.1 fun hlt =>
          (hlater _ hlt).2
            (congrArg (fun x => Fin.natAdd n (Fin.natAdd d x)) (srt.apply_symm_apply l).symm)
        have hf := hsrt hlt
        simp only [comp_apply, srt.apply_symm_apply, f] at hf
        by_cases hl : l ∈ P
        · left
          by_contra hx
          rw [if_pos hl, if_neg hx] at hf
          omega
        · exact Or.inr hl
  · refine crossesOnce_of_crossesOnceAt h hc he (ha _) (hΔ _) (hΔiff _)
      (γ := fun t => b (srt x) (t, 0)) ?_ (fun t => ?_) (fun t => (h.readPair_curve hr _ t).1)
      (hb.1 (srt x))
    · exact (by simpa using hr.cores.contMDiff (Fin.natAdd d (srt x)) :
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (b (srt x))).comp
          (contMDiff_id.prodMk contMDiff_const)
    · exact ((h.readPair_curve hr _ t).2).trans (by rw [Fin.append_right])
  · have hs₀ : ∀ i, sumEmbedding ι₀ (Fin.castAddEmb k) (Fin.castAdd d i) =
        Fin.castAdd (d + k) (ι₀ i) := fun i => by simp [sumEmbedding]
    have hs₁ : ∀ i : Fin d, sumEmbedding ι₀ (Fin.castAddEmb k) (Fin.natAdd n' i) =
        Fin.natAdd n (Fin.castAdd k i) := fun i => by simp [sumEmbedding]
    ext z
    constructor
    · rintro ⟨y, rfl⟩ ⟨p, hp⟩
      induction y using Fin.addCases with
      | left i =>
        replace hp := hp.trans (hs₀ i)
        rcases p with x | x
        · exact (hι₀.subset (mem_range_self i)) ⟨_, Fin.castAdd_injective _ _ hp⟩
        · have h1 : n + (d + (srt x).val) = (ι₀ i).val := congrArg Fin.val hp
          have h2 := (ι₀ i).isLt
          omega
      | right i =>
        replace hp := hp.trans (hs₁ i)
        rcases p with x | x
        · have h1 : (a (π (srt x))).val = n + i.val := congrArg Fin.val hp
          have h2 := (a (π (srt x))).isLt
          omega
        · have h1 : n + (d + (srt x).val) = n + i.val := congrArg Fin.val hp
          have h2 := i.isLt
          omega
    · intro hz
      induction z using Fin.addCases with
      | left i =>
        obtain ⟨i', rfl⟩ : i ∈ range ι₀ := by
          rw [hι₀]
          rintro ⟨l, rfl⟩
          exact hz ⟨.inl (srt.symm (π.symm l)), congrArg (Fin.castAdd (d + k))
            (show a (π (srt (srt.symm (π.symm l)))) = a l by
              rw [srt.apply_symm_apply, π.apply_symm_apply])⟩
        exact ⟨Fin.castAdd d i', hs₀ i'⟩
      | right i =>
        induction i using Fin.addCases with
        | left i => exact ⟨Fin.natAdd n' i, hs₁ i⟩
        | right l =>
          exact absurd ⟨.inr (srt.symm l),
            congrArg (fun x => Fin.natAdd n (Fin.natAdd d x)) (srt.apply_symm_apply l)⟩ hz

end Erasing

/-- The centres of both columns are rows at distance `1/8` from the axis. -/
theorem exists_pairCentre_eq (i : Fin (k + k)) :
    ∃ a l', |a| = (1 / 8 : ℝ) ∧ pairCentre k i = ⟨a, rowHeight k l'⟩ := by
  obtain ⟨a, l', ha, e⟩ := pairCentre_eq i
  exact ⟨a, l', by rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, e⟩

variable {σ : Fin k → ℝ × ℂ → Y.carrier} {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4}
  {ψ₂ : SphereThree → Y₂.carrier} {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}

/-- Tubes in the left part are read alike over one column and over both. -/
theorem readLink_eq_of_left (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {T : Fin d → ℝ × ℂ → Y.carrier} {T₂ : Fin d → ℝ × ℂ → Y₂.carrier}
    (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) (hT₂ : ∀ i p, j₂ (T₂ i p) = j (T i p))
    (hr : IsReadable (roundFramedLink h.circles) ψ T)
    (hr₂ : IsReadable (roundFramedLink h₂.circles) ψ₂ T₂) (i : Fin d) :
    (readLink h.gluing hr).curve i = (readLink h₂.gluing hr₂).curve i ∧
      (readLink h.gluing hr).framing i = (readLink h₂.gluing hr₂).framing i := by
  set G := readLink h.gluing hr
  let W : E3 → ℂ := fun p => planeCoord A (toSphereThree p)
  have hW : Continuous W := by
    simp only [W, Knot.toSphereThree_eq_stereoInv]
    exact ((Kirby.Straightening.continuous_secondCoord'.comp (A.symm.continuous.comp
      (continuous_subtype_val.comp Knot.contMDiff_stereoInv.continuous))).const_smul (1 / 2 : ℝ))
  have hpt : ∀ i t, G.curve i t ∉ (roundFramedLink h.circles).toLink.image ∧
      (W (G.curve i t)).re < 0 := fun i t => by
    obtain ⟨h1, h2⟩ := spaceLift_mem (hr.mem i (2 * Real.pi * t))
    refine ⟨h1, lt_of_not_ge fun hge => ?_⟩
    have h3 := h.apply_eq_self (q := toSphereThree (G.curve i t)) fun l =>
      le_trans (by
        rw [Complex.sub_re]
        show holeRadius k ≤ |(W (G.curve i t)).re - -(1 / 8)|
        linarith [le_abs_self ((W (G.curve i t)).re - -(1 / 8)), (holeRadius_mem k).2])
        (Complex.abs_re_le_norm _)
    have h4 := hleft i (2 * Real.pi * t, 0)
    rw [← h2] at h4
    change (secondCoord (j (ψ (toSphereThree (G.curve i t))))).re < -(1 / 32) at h4
    rw [h3] at h4
    have h5 : secondCoord ((1 / 2 : ℝ) • A.symm (toSphereThree (G.curve i t)).1) =
        W (G.curve i t) := by
      apply Complex.ext <;> simp [secondCoord, W, planeCoord]
    rw [h5] at h4
    linarith
  have hoff : ∀ {p : E3}, p ∉ (roundFramedLink h.circles).toLink.image → (W p).re < 0 →
      toSphereThree p ∉ (roundFramedLink h₂.circles).toLink.sphereImage ∧
        j₂ (ψ₂ (toSphereThree p)) = j (ψ (toSphereThree p)) := fun hp hre => by
    have h' : _ ∉ (roundFramedLink h.circles).toLink.sphereImage := fun hm =>
      hp (Canon.toSphereThree_injective.mem_set_image.1 hm)
    exact ⟨fun hm => h' ((planeCoord_mem_iff h h₂ hre).1 hm), (apply_eq_of_left h h₂ h' hre).1⟩
  have hoff₂ : ∀ i t, G.curve i t ∉ (roundFramedLink h₂.circles).toLink.image := fun i t hm =>
    (hoff (hpt i t).1 (hpt i t).2).1 (mem_image_of_mem _ hm)
  refine readLink_eq_of_band h₂.gluing hr₂ (G := G) (Equiv.refl _) ?_ (fun i t => ?_) i
  · rw [disjoint_left, image_toFramedLink G, image_toFramedLink (roundFramedLink h₂.circles)]
    intro x hx hx₂
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hoff₂ i t hx₂
  · refine h₂.isLevelCopy.tangentMap_injective ?_
    set v : TangentBundle (𝓡 3) E3 := G.toFramedLink.band i t
    have hev : (j₂ ∘ (ψ₂ ∘ toSphereThree)) =ᶠ[𝓝 (G.curve i t)] (j ∘ (ψ ∘ toSphereThree)) := by
      filter_upwards [(roundFramedLink h.circles).toLink.isCompact_image.isClosed.isOpen_compl
        |>.mem_nhds
        (hpt i t).1, (isOpen_lt (Complex.continuous_re.comp hW) continuous_const).mem_nhds
          (hpt i t).2] with p hp hre
      exact (hoff hp hre).2
    rw [← tangentMap_comp_at _ (h₂.isLevelCopy.1.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_gluing h₂.gluing (hoff₂ i t)).mdifferentiableAt (by simp))]
    have hE : tangentMap (𝓡 3) (𝓡 4) (j₂ ∘ ψ₂ ∘ toSphereThree) v =
        tangentMap (𝓡 3) (𝓡 4) (j ∘ ψ ∘ toSphereThree) v :=
      Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (by
        show mfderiv (𝓡 3) (𝓡 4) (j₂ ∘ ψ₂ ∘ toSphereThree) (G.curve i t) _ = _
        rw [hev.mfderiv_eq]
        rfl))
    refine hE.trans ?_
    rw [tangentMap_comp_at _ (h.isLevelCopy.1.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_gluing h.gluing (hpt i t).1).mdifferentiableAt (by simp)),
      tangentMap_readLink h.gluing hr i t]
    refine Bundle.TotalSpace.ext (hT₂ i _).symm (heq_of_eq ?_)
    have e : (j ∘ T i) = j₂ ∘ T₂ i := funext fun p => (hT₂ i p).symm
    set p : ℝ × ℂ := (2 * Real.pi * t, 0)
    have h1 := mfderiv_comp p (h.isLevelCopy.1.mdifferentiableAt (by simp))
      ((hr.cores.contMDiff i).mdifferentiableAt (by simp))
    rw [e, mfderiv_comp p (h₂.isLevelCopy.1.mdifferentiableAt (by simp))
      ((hr₂.cores.contMDiff i).mdifferentiableAt (by simp))] at h1
    exact (DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℂ))).symm

/-- The first tubes of two systems together are readable. -/
theorem isReadable_of_append {F : SpatialFramedLink} {T : Fin d → ℝ × ℂ → Y.carrier}
    {b : Fin n → ℝ × ℂ → Y.carrier} (hr : IsReadable F ψ (Fin.append T b)) :
    IsReadable F ψ T := by
  refine ⟨⟨fun i => ?_, fun i t w => ?_, fun i s => ?_, fun i l s t e => ?_⟩, fun i s => ?_⟩
  · simpa using hr.cores.contMDiff (Fin.castAdd n i)
  · simpa using hr.cores.periodic (Fin.castAdd n i) t w
  · have := hr.cores.mfderiv_bijective (Fin.castAdd n i) s
    rwa [Fin.append_left] at this
  · have := hr.cores.injective (Fin.castAdd n i) (Fin.castAdd n l) s t (by simpa using e)
    exact ⟨Fin.castAdd_injective _ _ this.1, this.2⟩
  · simpa using hr.mem (Fin.castAdd n i) s

/-- The link read off two systems together starts with the link read off the first. -/
theorem readLink_append_left {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ρ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ ρ) {T : Fin d → ℝ × ℂ → Y.carrier}
    {b : Fin n → ℝ × ℂ → Y.carrier} (hr : IsReadable F ψ (Fin.append T b))
    (hr' : IsReadable F ψ T) (i : Fin d) :
    (readLink g hr).curve (Fin.castAdd n i) = (readLink g hr').curve i ∧
      (readLink g hr).framing (Fin.castAdd n i) = (readLink g hr').framing i := by
  constructor <;> funext t <;> simp only [readLink] <;> rw [Fin.append_left]

/-- **Over one column and over both**: the right circles with ovals which cross their walls in
stages erase. -/
theorem areMoveRelated_doubled (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {T : Fin d → ℝ × ℂ → Y.carrier} {T₂ : Fin d → ℝ × ℂ → Y₂.carrier}
    (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) (hT₂ : ∀ i p, j₂ (T₂ i p) = j (T i p))
    {b : Fin k → ℝ × ℂ → Y₂.carrier} {π : Equiv.Perm (Fin k)} {P : Set (Fin k)}
    (hb : CrossesInStages (planeHeight j₂) (rightWall k j₂) π P b)
    (hr : IsReadable (roundFramedLink h.circles) ψ T)
    (hr₂ : IsReadable (roundFramedLink h₂.circles) ψ₂ (Fin.append T₂ b)) :
    AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
      (readPair h₂.gluing hr₂) (pairDots (isApart_readLink h₂.gluing hr₂)) := by
  have hwall : rightWall k j₂ = fun l => {y | secondCoord (j₂ y) ∈ sideSegment k 1 l} :=
    funext fun l => Set.ext fun y => mem_rightWall_iff y
  rw [hwall] at hb
  have her := areMoveRelated_erased h₂ exists_pairCentre_eq (.inl rfl) (a := Fin.natAdd k)
    (fun l => Fin.append_right _ _ l) (fun i s l hm => by
      have h1 := hleft i (s, 0)
      change (secondCoord (j (T i (s, 0)))).re < -(1 / 32) at h1
      rw [hT₂] at hm
      linarith [hm.2]) hb hr₂ (Fin.castAddEmb k) (Set.ext fun i => by
      induction i using Fin.addCases with
      | left l =>
        exact iff_of_true (mem_range_self l) fun ⟨l', e⟩ =>
          absurd (congrArg Fin.val e) (by simp; omega)
      | right l =>
        exact iff_of_false (fun ⟨l', e⟩ => absurd (congrArg Fin.val e) (by simp; omega))
          (not_not_intro (mem_range_self l)))
  refine AreMoveRelated.trans ?_ her.symm
  set ι := sumEmbedding (Fin.castAddEmb k : Fin k ↪ Fin (k + k))
    (Fin.castAddEmb k : Fin d ↪ Fin (d + k)) with hι
  have hs₀ : ∀ l, ι (Fin.castAdd d l) = Fin.castAdd (d + k) (Fin.castAdd k l) := fun l => by
    simp [hι, sumEmbedding]
  have hs₁ : ∀ i, ι (Fin.natAdd k i) = Fin.natAdd (k + k) (Fin.castAdd k i) := fun i => by
    simp [hι, sumEmbedding]
  have hr₂' := isReadable_of_append hr₂
  have hround : ∀ l, (roundFramedLink h₂.circles).curve (Fin.castAdd k l) =
        (roundFramedLink h.circles).curve l ∧
      (roundFramedLink h₂.circles).framing (Fin.castAdd k l) =
        (roundFramedLink h.circles).framing l := fun l => by
    have e : roundTube A (unitCentre (pairCentre k)) (√(holeRadius k ^ 2) / (1 / 2))
        (Fin.castAdd k l) = roundTube A (unitCentre (rowCentre k))
          (√(holeRadius k ^ 2) / (1 / 2)) l :=
      funext fun p => by simp [roundTube, unitCentre, pairCentre]
    refine ⟨funext fun t => congrFun e (t, 0), funext fun t => ?_⟩
    show fderiv ℝ (roundTube A (unitCentre (pairCentre k)) _ (Fin.castAdd k l)) (t, 0) _ =
      fderiv ℝ (roundTube A (unitCentre (rowCentre k)) _ l) (t, 0) _
    rw [e]
  refine areMoveRelated_of_isIsotopicVia (e := Equiv.refl _) (isIsotopicVia_of_curve_eq
    (U := readPair h.gluing hr) (U' := (readPair h₂.gluing hr₂).selectComponents ι)
    (Equiv.refl _) (fun z => ?_) fun z => ?_) fun z => ?_
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) z
    · exact (((congrArg (readPair h₂.gluing hr₂).curve (hs₀ l)).trans
        (SpatialFramedLink.join_curve_left (isApart_readLink h₂.gluing hr₂) _)).trans
          (hround l).1).trans
            (SpatialFramedLink.join_curve_left (isApart_readLink h.gluing hr) l).symm
    · exact (((congrArg (readPair h₂.gluing hr₂).curve (hs₁ i)).trans
        (SpatialFramedLink.join_curve_right (isApart_readLink h₂.gluing hr₂) _)).trans
          ((readLink_append_left h₂.gluing hr₂ hr₂' i).1.trans
            (readLink_eq_of_left h h₂ hleft hT₂ hr hr₂' i).1.symm)).trans
          (SpatialFramedLink.join_curve_right (isApart_readLink h.gluing hr) i).symm
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) z
    · exact (((congrArg (readPair h₂.gluing hr₂).framing (hs₀ l)).trans
        (SpatialFramedLink.join_framing_left (isApart_readLink h₂.gluing hr₂) _)).trans
          (hround l).2).trans
          (SpatialFramedLink.join_framing_left (isApart_readLink h.gluing hr) l).symm
    · exact (((congrArg (readPair h₂.gluing hr₂).framing (hs₁ i)).trans
        (SpatialFramedLink.join_framing_right (isApart_readLink h₂.gluing hr₂) _)).trans
          ((readLink_append_left h₂.gluing hr₂ hr₂' i).2.trans
            (readLink_eq_of_left h h₂ hleft hT₂ hr hr₂' i).2.symm)).trans
          (SpatialFramedLink.join_framing_right (isApart_readLink h.gluing hr) i).symm
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) z
    · exact iff_of_true ((congrArg Fin.val (hs₀ l)).trans_lt (Fin.castAdd k l).isLt) l.isLt
    · exact iff_of_false
        (fun hm => absurd hm
          (Nat.not_lt.2 ((Nat.le_add_right _ _).trans (congrArg Fin.val (hs₁ i)).ge)))
        fun hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _))

/-- **Tubes on the right do not see the ovals over the left walls.** -/
theorem areReadRelated_of_crosses_left (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {T : Fin d → ℝ × ℂ → Y₂.carrier} (hright : ∀ i s, -(1 / 32) < planeAbscissa j₂ (T i (s, 0)))
    {b b' : Fin k → ℝ × ℂ → Y₂.carrier} {π π' : Equiv.Perm (Fin k)} {P P' : Set (Fin k)}
    (hb : CrossesInStages (planeHeight j₂) (leftWall k j₂) π P b)
    (hb' : CrossesInStages (planeHeight j₂) (leftWall k j₂) π' P' b') :
    AreReadRelated h₂.gluing (Fin.append T b) (Fin.append T b') := fun hr hr' => by
  have hwall : leftWall k j₂ = fun l => {y | secondCoord (j₂ y) ∈ sideSegment k (-1) l} :=
    funext fun l => Set.ext fun y => mem_leftWall_iff y
  rw [hwall] at hb hb'
  have hrange : range (Fin.natAddEmb k : Fin k ↪ Fin (k + k)) = (range (Fin.castAdd k))ᶜ :=
    Set.ext fun i => by
      induction i using Fin.addCases with
      | left l =>
        exact iff_of_false (fun ⟨l', e⟩ => absurd (congrArg Fin.val e) (by simp; omega))
          (not_not_intro (mem_range_self l))
      | right l =>
        exact iff_of_true (mem_range_self l) fun ⟨l', e⟩ =>
          absurd (congrArg Fin.val e) (by simp; omega)
  have hT : ∀ i s l, secondCoord (j₂ (T i (s, 0))) ∉ sideSegment k (-1) l := fun i s l hm => by
    have h1 := hright i s
    simp only [planeAbscissa] at h1
    linarith [hm.2]
  have key : ∀ {π₀ : Equiv.Perm (Fin k)} {P₀ : Set (Fin k)} {b₀ : Fin k → ℝ × ℂ → Y₂.carrier},
      CrossesInStages (planeHeight j₂) (fun l => {y | secondCoord (j₂ y) ∈ sideSegment k (-1) l})
        π₀ P₀ b₀ → ∀ hr₀ : IsReadable (roundFramedLink h₂.circles) ψ₂ (Fin.append T b₀),
      AreMoveRelated (readPair h₂.gluing hr₀) (pairDots (isApart_readLink h₂.gluing hr₀))
        ((readPair h₂.gluing hr₀).selectComponents
          (sumEmbedding (Fin.natAddEmb k) (Fin.castAddEmb k)))
        (sumEmbedding (Fin.natAddEmb k) (Fin.castAddEmb k) ⁻¹'
          pairDots (isApart_readLink h₂.gluing hr₀)) :=
    fun hb₀ hr₀ => areMoveRelated_erased h₂ exists_pairCentre_eq (.inr rfl) (a := Fin.castAdd k)
      (fun l => by simp [pairCentre, rowCentre]; norm_num) hT hb₀ hr₀ _ hrange
  refine (key hb hr).trans (AreMoveRelated.trans ?_ (key hb' hr').symm)
  set ι := sumEmbedding (Fin.natAddEmb k : Fin k ↪ Fin (k + k))
    (Fin.castAddEmb k : Fin d ↪ Fin (d + k)) with hι
  have hs₁ : ∀ i, ι (Fin.natAdd k i) = Fin.natAdd (k + k) (Fin.castAdd k i) := fun i => by
    simp [hι, sumEmbedding]
  have hs₀ : ∀ l, ι (Fin.castAdd d l) = Fin.castAdd (d + k) (Fin.natAdd k l) := fun l => by
    simp [hι, sumEmbedding]
  have hT' := isReadable_of_append hr
  refine areMoveRelated_of_isIsotopicVia (e := Equiv.refl _) (isIsotopicVia_of_curve_eq
    (U := (readPair h₂.gluing hr).selectComponents ι)
    (U' := (readPair h₂.gluing hr').selectComponents ι) (Equiv.refl _) (fun z => ?_)
    fun z => ?_) fun z => Iff.rfl
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) z
    · exact ((congrArg (readPair h₂.gluing hr').curve (hs₀ l)).trans
        (SpatialFramedLink.join_curve_left (isApart_readLink h₂.gluing hr') _)).trans
        ((congrArg (readPair h₂.gluing hr).curve (hs₀ l)).trans
          (SpatialFramedLink.join_curve_left (isApart_readLink h₂.gluing hr) _)).symm
    · exact (((congrArg (readPair h₂.gluing hr').curve (hs₁ i)).trans
        (SpatialFramedLink.join_curve_right (isApart_readLink h₂.gluing hr') _)).trans
          (readLink_append_left h₂.gluing hr' hT' i).1).trans
        (((congrArg (readPair h₂.gluing hr).curve (hs₁ i)).trans
          (SpatialFramedLink.join_curve_right (isApart_readLink h₂.gluing hr) _)).trans
            (readLink_append_left h₂.gluing hr hT' i).1).symm
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) z
    · exact ((congrArg (readPair h₂.gluing hr').framing (hs₀ l)).trans
        (SpatialFramedLink.join_framing_left (isApart_readLink h₂.gluing hr') _)).trans
        ((congrArg (readPair h₂.gluing hr).framing (hs₀ l)).trans
          (SpatialFramedLink.join_framing_left (isApart_readLink h₂.gluing hr) _)).symm
    · exact (((congrArg (readPair h₂.gluing hr').framing (hs₁ i)).trans
        (SpatialFramedLink.join_framing_right (isApart_readLink h₂.gluing hr') _)).trans
          (readLink_append_left h₂.gluing hr' hT' i).2).trans
        (((congrArg (readPair h₂.gluing hr).framing (hs₁ i)).trans
          (SpatialFramedLink.join_framing_right (isApart_readLink h₂.gluing hr) _)).trans
            (readLink_append_left h₂.gluing hr hT' i).2).symm

end HandleCalculus.Calculus

end
