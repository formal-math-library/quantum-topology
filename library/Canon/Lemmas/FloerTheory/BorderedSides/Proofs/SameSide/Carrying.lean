/-
A diffeomorphism of the surfaces that carries the lower body of one placed diagram to the other's.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ArcValues
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.CappedConjugator
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ClosedDescent
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Ends
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Identification

/-!
# Carrying the lower body

The identification of the surfaces of two diagrams placed exactly at one side carries α-circles
to circles that kill and are killed by those of the other diagram in the closed surface.  Isotopies
make the bodies below one point equal, push the two punctures to it, and push it once more along
the loop of the capped surface by which the values of the arcs differ.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_carrying`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function BorderedFloer FloerAnalysis IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

/-- An isotopy supported off a closed set fixes its subsets. -/
private theorem image_eq_self {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {L K T : Set S}
    (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (hd : Disjoint L K) (hT : T ⊆ K) (t : ℝ) :
    A.map t '' T = T :=
  (image_congr fun x hx => A.map_eq_self t x fun hL => disjoint_left.1 hd hL (hT hx)).trans
    (image_id _)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- Diffeomorphisms of surfaces that preserve orientation compose. -/
private theorem positive_trans {f : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface}
    (hf : IsOrientationPreservingOn f univ)
    (A : ℝ → H'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × H'.Surface => A p.1 p.2)
    (h0 : ∀ x, A 0 x = x) : IsOrientationPreservingOn (f.trans (A 1)) univ := fun x _ => by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans (A 1)) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A 1) (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
    mfderiv_comp x ((A 1).mdifferentiable (by simp) _) (f.mdifferentiable (by simp) x)
  rw [hc]
  exact lt_of_lt_of_eq (mul_pos (FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A hA h0 1
    (f x) trivial) (hf x trivial)) (det_comp_clm _ _).symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {ψ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → Y}
  {U : Set P} {e : H.Surface → P} {e' : H'.Surface → P}

/-- **The lower body carried across**, by a map homotopic to the identification. -/
theorem IsPlaced.exists_carrying (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι)
    (hU : Bridge.Stable.IsLocallyFlat U) (h : IsPlaced H o ψ ι U e) (hx : IsExact H ι U e)
    (h' : IsPlaced H' o ψ ι U e') (hx' : IsExact H' ι U e') :
    ∃ (g M : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface) (K : C(I × H.Surface, H'.Surface)),
      (∀ x, e' (g x) = e x) ∧ (∀ x, K (0, x) = g x) ∧ (∀ x, K (1, x) = M x) ∧
      IsOrientationPreservingOn M univ ∧ M H.puncture = H'.puncture ∧
      HaveSameBody H'.puncture (fun i => M '' range (H.alpha i))
        (fun j => range (H'.alpha j)) ∧
      ∀ (G : Type) [Group G] (φ : H'.Surface → H'.Surface → G) (hφ : IsLocalCocycle φ),
        (∀ j, Killed φ (range (H'.alpha j))) →
          ∀ q s s', ∀ (hs : LeavesBy H q s) (hs' : LeavesBy H' q s'),
            hφ.holonomy (M H.puncture)
                (Path.Homotopic.Quotient.mk ((arcLoop H q s hs.1).map M.continuous)) =
              hφ.holonomy H'.puncture (Path.Homotopic.Quotient.mk (arcLoop H' q s' hs'.1)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  obtain ⟨g, hg, hgpos⟩ := h.exists_identification hι hU h'
  -- the kills in the closed surface
  have hk : ∀ j, IsKilledBy (fun i => range (g ∘ H.alpha i)) (range (H'.alpha j)) := fun j => by
    obtain ⟨F, hF, hFb⟩ := h'.alpha_null j
    have hkj : IsKilledBy (fun i => range (H.alpha i)) (range (g.symm ∘ H'.alpha j)) :=
      hx.alpha_extends.isKilledBy ((H'.circle_spec.2.1 j).1.diffeomorph_comp g.symm).isEmbedding
        F hF fun ζ u hu => (hFb ζ u hu).trans (congrArg ι (by rw [comp_apply, ← hg]; simp))
    intro G _ φ hφ hA
    have hk' := Killed.map_homeomorph g.toHomeomorph
      (hkj G _ (isLocalCocycle_comap hφ g.continuous) fun i =>
        Killed.comap g.continuous (range_comp g (H.alpha i) ▸ hA i))
    rwa [← range_comp,
      show g.toHomeomorph ∘ g.symm ∘ H'.alpha j = H'.alpha j from funext fun u => by
        exact g.apply_symm_apply _] at hk'
  have hk' : ∀ i, IsKilledBy (fun j => range (H'.alpha j)) (range (g ∘ H.alpha i)) := fun i => by
    obtain ⟨F, hF, hFb⟩ := h.alpha_null i
    exact hx'.alpha_extends.isKilledBy
      ((H.circle_spec.2.1 i).1.diffeomorph_comp g).isEmbedding F hF fun ζ u hu =>
        (hFb ζ u hu).trans (congrArg ι (hg _).symm)
  obtain ⟨Ψ, p, hbody⟩ := hasBodyUpToIsotopy_of_killed (isSystem_comp_alpha g)
    (isSystem_comp_alpha (Diffeomorph.refl 𝓘(ℝ, ℂ) H'.Surface ∞)) hk hk'
  change HaveSameBody p (fun i => Ψ.map 1 '' range (g ∘ H.alpha i)) fun j => range (H'.alpha j)
    at hbody
  set Kα' := ⋃ j, range (H'.alpha j)
  have hKc : IsClosed Kα' := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (H'.circle_spec.2.1 j).1.isEmbedding.continuous).isClosed
  have hpKα' : H'.puncture ∉ Kα' := fun hm =>
    let ⟨j, hj⟩ := mem_iUnion.1 hm
    disjoint_left.1 (H'.circle_spec.2.1 j).2 hj H'.endChart_spec.1
  have : LocallyPathConnectedSpace H'.Surface := ChartedSpace.locallyPathConnectedSpace ℂ _
  have hjoin : ∀ {T : Set H'.Surface}, IsClosed T → IsPreconnected Tᶜ → ∀ {a b : H'.Surface},
      a ∉ T → b ∉ T → ∃ c : Path a b, ∀ t, c t ∉ T := fun {T} hT hTc {a b} ha hb => by
    obtain ⟨c, hc⟩ := (((hT.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨⟨a, ha⟩, hTc⟩).joinedIn a ha b hb)
    exact ⟨c, hc⟩
  -- the point under the body to the puncture of the second
  obtain ⟨c₁, hc₁⟩ := hjoin hKc
    (isSystem_comp_alpha (Diffeomorph.refl 𝓘(ℝ, ℂ) H'.Surface ∞)).isPreconnected_compl
    (fun hm => let ⟨j, hj⟩ := mem_iUnion.1 hm; hbody.notMem_right j hj) hpKα'
  obtain ⟨L₁, S₁, p₁, -, -, hL₁, hp₁, -, -⟩ := exists_pushAlong hKc c₁ hc₁
  have hS₁p : S₁.map 1 p = H'.puncture := by simpa using (hp₁ 1).symm
  have hbody₁ := hbody.image (S₁.map 1).toHomeomorph
  have hfix₁ : (fun j => (S₁.map 1).toHomeomorph '' range (H'.alpha j)) =
      fun j => range (H'.alpha j) :=
    funext fun j => image_eq_self S₁ hL₁ (subset_iUnion (fun j => range (H'.alpha j)) j) 1
  rw [hfix₁, show (S₁.map 1).toHomeomorph p = H'.puncture from hS₁p] at hbody₁
  -- the puncture of the first to that of the second
  set g₁ := (g.trans (Ψ.map 1)).trans (S₁.map 1)
  have hg₁ : ∀ i, range (g₁ ∘ H.alpha i) =
      (S₁.map 1).toHomeomorph '' (Ψ.map 1 '' range (g ∘ H.alpha i)) := fun i => by
    rw [← range_comp, ← range_comp]
    rfl
  set K₁ := ⋃ i, range (g₁ ∘ H.alpha i)
  have hK₁ : IsClosed K₁ := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (g₁.continuous.comp (H.circle_spec.2.1 i).1.isEmbedding.continuous)).isClosed
  obtain ⟨c₂, hc₂⟩ := hjoin hK₁ (isSystem_comp_alpha g₁).isPreconnected_compl
    (a := g₁ H.puncture) (b := H'.puncture)
    (fun hm => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self u)
        (g₁.injective hu ▸ H.endChart_spec.1))
    (fun hm => let ⟨i, hi⟩ := mem_iUnion.1 hm; hbody₁.notMem_left i (hg₁ i ▸ hi))
  obtain ⟨L₂, S₂, p₂, -, -, hL₂, hp₂, -, -⟩ := exists_pushAlong hK₁ c₂ hc₂
  set M₀ := g₁.trans (S₂.map 1)
  have hM₀p : M₀ H.puncture = H'.puncture := by
    show S₂.map 1 (g₁ H.puncture) = _
    simpa using (hp₂ 1).symm
  have hM₀α : ∀ i, M₀ '' range (H.alpha i) =
      (S₁.map 1).toHomeomorph '' (Ψ.map 1 '' range (g ∘ H.alpha i)) := fun i => by
    rw [← hg₁, ← image_eq_self S₂ hL₂ (subset_iUnion (fun i => range (g₁ ∘ H.alpha i)) i) 1,
      ← range_comp, ← range_comp]
    rfl
  have hbody₀ : HaveSameBody H'.puncture (fun i => M₀ '' range (H.alpha i))
      fun j => range (H'.alpha j) := by simpa only [hM₀α] using hbody₁
  let K₀ : C(I × H.Surface, H'.Surface) :=
    ⟨fun z => S₂.map (z.1 : ℝ) (S₁.map (z.1 : ℝ) (Ψ.map (z.1 : ℝ) (g z.2))), by
      have ht : Continuous fun z : I × H.Surface => (z.1 : ℝ) := by fun_prop
      exact S₂.contMDiff_map.continuous.comp (ht.prodMk (S₁.contMDiff_map.continuous.comp
        (ht.prodMk (Ψ.contMDiff_map.continuous.comp
          (ht.prodMk (g.continuous.comp continuous_snd))))))⟩
  have hK₀0 : ∀ x, K₀ (0, x) = g x := fun x => by
    simp [K₀, Ψ.map_zero, S₁.map_zero, S₂.map_zero]
  have hK₀1 : ∀ x, K₀ (1, x) = M₀ x := fun x => rfl
  -- the values of the arcs differ by one conjugation
  let track : Path (g H.puncture) H'.puncture :=
    { toFun := fun r => K₀ (r, H.puncture)
      continuous_toFun := by fun_prop
      source' := hK₀0 _
      target' := (hK₀1 _).trans hM₀p }
  let arc₀ : ∀ q (s : ℝ), |s| = 1 → Path H'.puncture H'.puncture := fun q s hs =>
    ((arcLoop H q s hs).map M₀.continuous).cast hM₀p.symm hM₀p.symm
  let J := {x : Fin (4 * k) × ℝ × ℝ // LeavesBy H x.1 x.2.1 ∧ LeavesBy H' x.1 x.2.2}
  have hoff : ∀ (x : J) t, arc₀ x.1.1 x.1.2.1 x.2.1.1 t ∉ ⋃ i, M₀ '' range (H.alpha i) := by
    intro x t ht
    obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 ht
    exact arcLoop_notMem x.2.1.1 t (mem_iUnion.2 ⟨i, M₀.injective hye ▸ hy⟩)
  choose a ha hav using fun x : J => hbody₀.exists_loop _ (hoff x)
  have : SecondCountableTopology H'.Surface := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  obtain ⟨C⟩ := nonempty_capping (fun j => (H'.circle_spec.2.1 j).1) H'.circle_spec.2.2.2
  have : PreconnectedSpace C.Surface :=
    preconnectedSpace_capped (isSystem_comp_alpha (Diffeomorph.refl 𝓘(ℝ, ℂ) H'.Surface ∞)) C
  obtain ⟨u, hu, huv⟩ := exists_conjugating_loop C H'.circle_spec.2.2.2 hpKα'
    (b := fun x : J => arcLoop H' x.1.1 x.1.2.2 x.2.2.1) ha (fun x => arcLoop_notMem _)
    fun G _ φ hφ hkill => by
      obtain ⟨d, hd⟩ :=
        h.exists_arc_conjugator hι.contMDiff.continuous h' hx' g.continuous hg hφ hkill
      obtain ⟨w, hw, -⟩ := hφ.exists_follows track.continuous (1 : G)
      refine ⟨w 1 * (w 0)⁻¹ * d, fun x => ?_⟩
      rw [← hav x G φ hφ hkill, hφ.holonomy_eq_conj_of_homotopy (τ := track)
        (a := (arcLoop H x.1.1 x.1.2.1 x.2.1.1).map g.continuous)
        (b := arc₀ x.1.1 x.1.2.1 x.2.1.1)
        ⟨fun z => K₀ (z.2, arcLoop H x.1.1 x.1.2.1 x.2.1.1 z.1), by fun_prop⟩
        (fun t => hK₀0 _) (fun t => hK₀1 _)
        (fun r => congrArg (fun y => K₀ (r, y)) (Path.source _))
        (fun r => congrArg (fun y => K₀ (r, y)) (Path.target _)) hw,
        hd _ _ _ x.2.1 x.2.2]
      group
  -- the last push
  obtain ⟨L₃, S₃, p₃, F₃, -, hL₃, hp₃, -, -⟩ := exists_pushAlong hKc u hu
  have hS₃p : S₃.map 1 H'.puncture = H'.puncture := by simpa using (hp₃ 1).symm
  set M := M₀.trans (S₃.map 1)
  have hMp : M H.puncture = H'.puncture := (congrArg (S₃.map 1) hM₀p).trans hS₃p
  have hbody₃ := hbody₀.image (S₃.map 1).toHomeomorph
  rw [show (fun j => (S₃.map 1).toHomeomorph '' range (H'.alpha j)) = fun j => range (H'.alpha j)
      from funext fun j => image_eq_self S₃ hL₃ (subset_iUnion (fun j => range (H'.alpha j)) j) 1,
    show (S₃.map 1).toHomeomorph H'.puncture = H'.puncture from hS₃p] at hbody₃
  let K : C(I × H.Surface, H'.Surface) :=
    ⟨fun z => S₃.map (z.1 : ℝ) (K₀ z), S₃.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk K₀.continuous)⟩
  have hpos : IsOrientationPreservingOn M univ :=
    positive_trans (positive_trans (positive_trans (positive_trans hgpos Ψ.map Ψ.contMDiff_map
      Ψ.map_zero) S₁.map S₁.contMDiff_map S₁.map_zero) S₂.map S₂.contMDiff_map S₂.map_zero)
      S₃.map S₃.contMDiff_map S₃.map_zero
  refine ⟨g, M, K, hg, fun x => by simp [K, hK₀0, S₃.map_zero], fun x => rfl, hpos, hMp, ?_,
    fun G _ φ hφ hkill q s s' hs hs' => ?_⟩
  · convert hbody₃ using 2 with i
    exact image_comp (S₃.map 1) M₀ _
  · obtain ⟨w, hw, -⟩ := hφ.exists_follows p₃.continuous (1 : G)
    let b₃ : Path H'.puncture H'.puncture :=
      ((arcLoop H q s hs.1).map M.continuous).cast hMp.symm hMp.symm
    have hpath : hφ.holonomy (M H.puncture)
        (Path.Homotopic.Quotient.mk ((arcLoop H q s hs.1).map M.continuous)) =
        hφ.holonomy H'.puncture (Path.Homotopic.Quotient.mk b₃) := by
      obtain ⟨v, hv, -⟩ := hφ.exists_follows (b₃.continuous) (1 : G)
      rw [hφ.holonomy_eq_of_follows hv]
      exact hφ.holonomy_eq_of_follows (c := (arcLoop H q s hs.1).map M.continuous) hv
    rw [hpath, hφ.holonomy_eq_conj_of_homotopy (τ := p₃) (a := arc₀ q s hs.1) (b := b₃)
      ⟨fun z => S₃.map (z.2 : ℝ) (arc₀ q s hs.1 z.1), S₃.contMDiff_map.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          ((arc₀ q s hs.1).continuous.comp continuous_fst))⟩
      (fun t => S₃.map_zero _) (fun t => rfl)
      (fun r => by
        show S₃.map (r : ℝ) (arc₀ q s hs.1 0) = _
        rw [Path.source, hp₃])
      (fun r => by
        show S₃.map (r : ℝ) (arc₀ q s hs.1 1) = _
        rw [Path.target, hp₃]) hw,
      ← hφ.holonomy_eq_of_follows hw,
      show Path.Homotopic.Quotient.mk p₃ = Path.Homotopic.Quotient.mk u from Quotient.sound ⟨F₃⟩,
      hav ⟨(q, s, s'), hs, hs'⟩ G φ hφ hkill]
    exact huv G φ hφ hkill ⟨(q, s, s'), hs, hs'⟩

end FloerTheory.BorderedSides

end
