/-
Fillings moved by supported families in all the charts at once.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy

/-!
# Moves inside the charts

One supported family in the domain of each chart gives an isotopy of `W`.  If the families keep
the thin tubes and carry sheets to sheets at all times, they move a filling with sheets and with
balls off the tubes through transverse fillings.

## Main results

* `Lasagna.HandleChart.exists_isotopy_charts`: the isotopy.
* `Lasagna.HandleChart.IsSheets.exists_moved`: the moved filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A map that is the identity near the foot of a vector fixes it. -/
theorem tangentMap_eq_self_of_eventuallyEq {φ : W → W} {v : TangentBundle (𝓡∂ 4) W}
    (h : φ =ᶠ[𝓝 v.proj] _root_.id) : tangentMap (𝓡∂ 4) (𝓡∂ 4) φ v = v := by
  obtain ⟨x, v⟩ := v
  have hd : mfderiv (𝓡∂ 4) (𝓡∂ 4) φ x = mfderiv (𝓡∂ 4) (𝓡∂ 4) (_root_.id : W → W) x :=
    Filter.EventuallyEq.mfderiv_eq h
  simp only [tangentMap]
  exact Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq (by rw [hd, mfderiv_id]; rfl))

namespace HandleChart

variable [T2Space W] (H : HandleChart o g η T)

/-- **An isotopy from families in all charts.** -/
theorem exists_isotopy_charts {O : Fin m → Set (ℂ × ℂ)} {Θ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ}
    (hO : ∀ i, O i ⊆ handleDomain) (hΘ : ∀ i, Manifold.IsSupportedFamily (O i) (Θ i)) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun p : ℝ × W => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
      (∀ u x, (∀ i, x ∉ H i '' O i) → ψ u x = x) ∧
      (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧
        ∀ u, ∀ x ∉ C, ψ u x = x) ∧
      (∀ u i, ∀ q ∈ handleDomain, ψ u (H i q) = H i (Θ i u q)) ∧
      ∀ u i, ∀ q ∈ handleDomain, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u) (H.push i q v) =
        H.push i (Θ i u q) (fderiv ℝ (Θ i u) q v) := by
  classical
  have hdom : IsOpen handleDomain := isOpen_ball.prod isOpen_ball
  let Θs : Finset (Fin m) → Fin m → ℝ → ℂ × ℂ → ℂ × ℂ :=
    fun s i => if i ∈ s then Θ i else fun _ q => q
  have hΘs : ∀ s i, Manifold.IsSupportedFamily (O i) (Θs s i) := fun s i => by
    simp only [Θs]
    split
    · exact hΘ i
    · exact .refl _
  suffices ∀ s : Finset (Fin m), ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun p : ℝ × W => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
      (∀ u x, (∀ i ∈ s, x ∉ H i '' O i) → ψ u x = x) ∧
      (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧
        ∀ u, ∀ x ∉ C, ψ u x = x) ∧
      (∀ u i, ∀ q ∈ handleDomain, ψ u (H i q) = H i (Θs s i u q)) ∧
      ∀ u i, ∀ q ∈ handleDomain, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u) (H.push i q v) =
        H.push i (Θs s i u q) (fderiv ℝ (Θs s i u) q v) by
    obtain ⟨ψ, h1, h2, h3, h4, hC, h5, h6⟩ := this Finset.univ
    exact ⟨ψ, h1, h2, h3, fun u x hx => h4 u x fun i _ => hx i, hC,
      fun u i q hq => by simpa [Θs] using h5 u i q hq,
      fun u i q hq v => by simpa [Θs] using h6 u i q hq v⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, ⟨∅, isCompact_empty, by simp, fun _ _ _ => rfl⟩,
      fun u i q _ => by simp [Θs], fun u i q _ v => ?_⟩
    simp [Θs, tangentMap_id]
  | @insert a s ha ih =>
    obtain ⟨ψ, h1, h2, h3, h4, ⟨C₀, hC₀, hC₀i, hC₀f⟩, h5, h6⟩ := ih
    obtain ⟨θ, t1, t2, t3, ⟨C, hCc, hC, -, t4⟩, t5, t6⟩ := exists_isotopy_implant hdom
      (fun z hz => H.isLocalDiffeomorphAt' a z hz)
      (fun x hx y hy e => (H.injective' a a x hx y hy e).2) (hO a) (hΘ a)
    have hfix : ∀ u i, i ≠ a → ∀ q ∈ handleDomain,
        (θ u : W → W) =ᶠ[𝓝 (H i q)] _root_.id := fun u i hi q hq => by
      filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt hdom
        fun z hz => H.isLocalDiffeomorphAt' i z hz).mem_nhds (mem_image_of_mem _ hq)] with x hx
      obtain ⟨q', hq', rfl⟩ := hx
      refine t4 u _ ?_
      rintro ⟨y, hy, hye⟩
      exact hi (H.injective' a i y (hO a (hC hy)) q' hq' hye).1.symm
    have hins : ∀ u i q, Θs (insert a s) i u q =
        if i = a then Θ a u (Θs s a u q) else Θs s i u q := fun u i q => by
      rcases eq_or_ne i a with rfl | hne <;> simp [Θs, *]
    refine ⟨fun u => (ψ u).trans (θ u), ?_, fun x => by simp [h2, t2],
      fun u x hx => by simp [h3 u x hx, t3 u x hx], fun u x hx => ?_, ?_, fun u i q hq => ?_,
      fun u i q hq v => ?_⟩
    · exact t1.comp (contMDiff_fst.prodMk h1)
    · rw [Diffeomorph.coe_trans, comp_apply, h4 u x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        t4 u x fun h => hx a (Finset.mem_insert_self a s) (image_mono hC h)]
    · refine ⟨C₀ ∪ H a '' C, hC₀.union (hCc.image_of_continuousOn fun q hq =>
        (H.isLocalDiffeomorphAt' a q (hO a (hC hq))).contMDiffAt.continuousAt.continuousWithinAt),
        ?_, fun u x hx => by
          rw [Diffeomorph.coe_trans, comp_apply, hC₀f u x fun h => hx (Or.inl h),
            t4 u x fun h => hx (Or.inr h)]⟩
      rintro x (hx | ⟨q, hq, rfl⟩)
      · exact hC₀i x hx
      · exact H.isInteriorPoint' a q (hO a (hC hq))
    · have hq' := ((hΘs s i).mono (hO i)).mem_iff u q |>.2 hq
      rw [Diffeomorph.coe_trans, comp_apply, h5 u i q hq, hins]
      rcases eq_or_ne i a with rfl | hne
      · rw [if_pos rfl, t5 u _ hq']
      · rw [if_neg hne]
        exact (hfix u i hne _ hq').eq_of_nhds
    · have hq' := ((hΘs s i).mono (hO i)).mem_iff u q |>.2 hq
      rw [tangentMap_trans_apply, h6 u i q hq v]
      rcases eq_or_ne i a with rfl | hne
      · have e : Θs s i = fun _ q => q := by simp [Θs, ha]
        have e' : Θs (insert i s) i = Θ i := by simp [Θs]
        rw [e, e', fderiv_fun_id, ContinuousLinearMap.id_apply]
        exact t6 u q hq v
      · have e : Θs (insert a s) i = Θs s i := by simp [Θs, hne]
        rw [e]
        exact tangentMap_eq_self_of_eventuallyEq (hfix u i hne _ hq')

variable {H} {ι : Type} [Finite ι] {Ls : ι → SphereLink} {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ}
  {z : Strand k → ℂ → ℂ} {ν : Strand k → ℂ → ℂ × ℂ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- A transverse isotopy which moves only points of a compact set in the interior. -/
def SupportedIsotopic (H : HandleChart o g η T)
    (F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W, F.IsIsotopyTo ψ F' ∧
    (∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames)) ∧
    ∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧
      ∀ u, ∀ x ∉ C, ψ u x = x

/-- A supported transverse isotopy is a transverse isotopy. -/
theorem SupportedIsotopic.transverseIsotopic {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (h : H.SupportedIsotopic F F') : H.TransverseIsotopic F F' :=
  let ⟨ψ, hψ, ht, _⟩ := h
  ⟨ψ, hψ, ht⟩

/-- Supported transverse isotopies compose. -/
theorem SupportedIsotopic.trans {F' F'' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (h : H.SupportedIsotopic F F') (h' : H.SupportedIsotopic F' F'') :
    H.SupportedIsotopic F F'' := by
  obtain ⟨ψ, hψ, htr, C, hC, hCi, hCf⟩ := h
  obtain ⟨ψ', hψ', htr', C', hC', hCi', hCf'⟩ := h'
  refine ⟨_, hψ.trans hψ', ?_, C ∪ C', hC.union hC', fun x hx => hx.elim (hCi x) (hCi' x),
    fun u x hx => by
      show (Filling.thenIsotopy ψ ψ' u) x = x
      simp [Filling.thenIsotopy, hCf _ x fun h => hx (Or.inl h),
        hCf' _ x fun h => hx (Or.inr h)]⟩
  exact fun u _ => isTransverse_thenIsotopy hψ htr hψ' htr' u

/-- The stages of the moved surface of `exists_moved`. -/
theorem IsSheets.isSheets_stage {S S' : Surface (𝓡∂ 4) W} (h : H.IsSheets ε S z ν)
    {Θ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : ∀ i, Manifold.IsSupportedFamily (handleTube ε) (Θ i)) (u : ℝ) {z' : Strand k → ℂ → ℂ}
    (hz : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Θ a.1 u (w, z a w) = (w, z' a w))
    {φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hφ : ∀ i, ∀ q ∈ handleDomain, φ (H i q) = H i (Θ i u q))
    (hdφ : ∀ i, ∀ q ∈ handleDomain, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i q v) =
      H.push i (Θ i u q) (fderiv ℝ (Θ i u) q v))
    (hc : φ '' S.carrier = S'.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' S.frames =
      S'.frames)
    (hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' S.normal = S'.normal) :
    H.IsSheets ε S' z' fun a w => fderiv ℝ (Θ a.1 u) (w, z a w) (ν a w) :=
  h.map (fun i => (hΘ i).contDiff u) (fun i q => ((hΘ i).bijective_fderiv u q).1)
    (fun i => (hΘ i).mapsTo u)
    (fun i q hq => by
      obtain ⟨p, rfl⟩ := ((hΘ i).bijective u).2 q
      exact ⟨p, ((hΘ i).mem_iff u p).1 hq, rfl⟩)
    (fun i q hq => hφ i q (handleTube_subset h.le_one hq))
    (fun i q hq => hdφ i q (handleTube_subset h.le_one hq)) hz hc hf hn

/-- **The moved filling.**  Families in the tubes which carry sheets to sheets at all times move
a filling with balls off the tubes through transverse fillings to one with the new sheets. -/
theorem IsSheets.exists_moved (h : H.IsSheets ε F.surface z ν)
    (hB : ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image)
    {Θ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : ∀ i, Manifold.IsSupportedFamily (handleTube ε) (Θ i))
    {Z : ℝ → Strand k → ℂ → ℂ}
    (hz : ∀ u, ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Θ a.1 u (w, z a w) = (w, Z u a w)) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls, H.SupportedIsotopic F F' ∧
      H.IsSheets ε F'.surface (Z 1) (fun a w => fderiv ℝ (Θ a.1 1) (w, z a w) (ν a w)) ∧
      ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F'.ball j).image := by
  have hdom := handleTube_subset h.le_one
  obtain ⟨ψ, h1, h2, h3, h4, hC, h5, h6⟩ := H.exists_isotopy_charts (fun _ => hdom) hΘ
  obtain ⟨F', hF', -, -⟩ := F.exists_isIsotopyTo h1 h2 h3
  have hball : ∀ u j, ψ u '' (F.ball j).image = (F.ball j).image := fun u j =>
    (image_congr fun x hx => h4 u x fun i => by
      rintro ⟨q, hq, rfl⟩
      exact hB j i q hq hx).trans (image_id' _)
  have hB' : ∀ u j i, ∀ q ∈ handleTube ε, H i q ∉ ψ u '' (F.ball j).image := fun u j i q hq => by
    rw [hball]
    exact hB j i q hq
  obtain ⟨-, -, -, -, hc, hf, hn⟩ := id hF'
  refine ⟨F', ⟨ψ, hF', fun u _ => ?_, hC⟩,
    h.isSheets_stage hΘ 1 (hz 1) (h5 1) (h6 1) hc hf hn, fun j => ?_⟩
  · have hs : H.IsSheets ε (F.surface.push (ψ u)) (Z u)
        fun a w => fderiv ℝ (Θ a.1 u) (w, z a w) (ν a w) :=
      h.isSheets_stage hΘ u (hz u) (h5 u) (h6 u) rfl rfl rfl
    exact hs.isTransverse (hB' u)
  · rw [← image_image_ball hF']
    exact hB' 1 j

end HandleChart

end Lasagna

end
