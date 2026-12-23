/-
Admissible position of circles relative to a closed set that may cut the surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Fingers
import Canon.Lemmas.FloerAnalysis.ISO.RelativeAdmissible

/-!
# Admissible position transverse to a curve

Let the closed set `P` miss a system of circles, and let base points of `P` lie off a second
system and in the closure of every component of the complement of the first one and `P`.  An
isotopy of compact support off `P` carries the first system to one that crosses the second one,
forms an admissible diagram with it and is transverse to a given set that is covered, on compact
sets, by smooth closed curves in it.

## Main results

* `FarFloer.Isotopy.transverse_of_range_eq_of_contMDiff`: transversality to a smooth curve
  depends on the point set of an embedded circle alone.
* `FarFloer.Isotopy.exists_ambientIsotopy_admissible_transverse`: the position.
-/

open Set Filter Topology
open Manifold3 (IsAdmissibleDiagram circleSet)
open HeegaardFloer (velocity)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S] {n : ℕ}

/-- A smooth curve that is transverse to an embedded circle is transverse to every embedded
circle with the same points. -/
theorem transverse_of_range_eq_of_contMDiff {a b b' : Circle → S}
    (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hb' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b') (hr : range b' = range b)
    (h : ∀ s t, a s = b t → (conj (velocity a s) * velocity b t).im ≠ 0) {s t : Circle}
    (hst : a s = b' t) : (conj (velocity a s) * velocity b' t).im ≠ 0 := by
  have hsm : ∀ {d : Circle → S}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ d →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => d (Circle.exp θ) := fun hd =>
    (hd.comp contMDiff_circleExp).of_le (by simp)
  have harea : ∀ u w : ℂ, (conj u * w).im = signedArea u w := fun u w => by
    simp [signedArea, Complex.mul_im]
    ring
  have hsys : ∀ {d : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d →
      IsCircleSystem (∅ : Set S) fun _ : Fin 1 => d ∘ Circle.exp := fun {d} hd =>
    isCircleSystem_comp_exp (fun _ => hd) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ => disjoint_empty _
  have h0 : IsTransverse (fun _ : Fin 1 => a ∘ Circle.exp) fun _ : Fin 1 => b ∘ Circle.exp := by
    intro _ _ σ θ hσθ
    show signedArea (curveVelocity (fun u : ℝ => a (Circle.exp u)) σ)
      (curveVelocity (fun u : ℝ => b (Circle.exp u)) θ) ≠ 0
    rw [RegionIndex.curveVelocity_comp_exp (hsm ha),
      RegionIndex.curveVelocity_comp_exp (hsm hb.contMDiff), ← harea]
    exact h _ _ hσθ
  have h1 := h0.of_range_eq (hsys hb) (hsys hb') fun _ => ⟨0, by
    rw [Circle.exp_surjective.range_comp, Circle.exp_surjective.range_comp, hr]⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, Circle.exp σ = s := ⟨_, Circle.exp_arg s⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = t := ⟨_, Circle.exp_arg t⟩
  have h2 : signedArea (curveVelocity (fun u : ℝ => a (Circle.exp u)) σ)
      (curveVelocity (fun u : ℝ => b' (Circle.exp u)) θ) ≠ 0 := h1 0 0 σ θ hst
  rwa [RegionIndex.curveVelocity_comp_exp (hsm ha),
    RegionIndex.curveVelocity_comp_exp (hsm hb'.contMDiff), ← harea] at h2

/-- **Admissible position transverse to a curve, with support off a closed set.** -/
theorem exists_ambientIsotopy_admissible_transverse {a c : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {b P E : Set S} (hP : IsClosed P) (hbP : b ⊆ P) (hba : Disjoint b (circleSet a))
    (hPc : Disjoint P (circleSet c))
    (hcl : ∀ x ∉ circleSet c ∪ P,
      ∃ y ∈ b, y ∈ closure (connectedComponentIn (circleSet c ∪ P)ᶜ x))
    (hacomp : ∀ x ∉ circleSet a, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet a)ᶜ x)
    (hccomp : ∀ x ∉ circleSet c, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c)ᶜ x)
    (hE : ∀ L : Set S, IsCompact L → ∃ (m : ℕ) (e : Fin m → Circle → S),
      (∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k)) ∧ (∀ k, range (e k) ⊆ E) ∧
        E ∩ L ⊆ ⋃ k, range (e k)) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L P ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      HeegaardFloer.CurveFamily.Crosses a (fun i => Φ.map 1 ∘ c i) ∧
      IsAdmissibleDiagram univ a (fun i => Φ.map 1 ∘ c i) b ∧
      ∀ i s, Φ.map 1 (c i s) ∈ E → ∃ e : Circle → S, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ e ∧
        range e ⊆ E ∧ ∃ t, e t = Φ.map 1 (c i s) ∧
          (conj (velocity e t) * velocity (Φ.map 1 ∘ c i) s).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hc hcd
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles ha had
  have hFu : F.union = circleSet c := union_eq_circleSet (congrArg range (funext hF))
  have hGu : G.union = circleSet a := union_eq_circleSet (congrArg range (funext hG))
  set U : Set S := (circleSet a)ᶜ with hU
  have hUo : IsOpen U := (hGu ▸ G.isClosed_union).isOpen_compl
  have hbU : b ⊆ U := fun y hy => disjoint_left.1 hba hy
  have hjoin : ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x := by
    intro x hx
    rw [hGu] at hx ⊢
    obtain ⟨y, hy, hyx⟩ := hacomp x hx
    exact ⟨y, hy, (((hUo.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn y hyx x
      (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _)⟩
  -- fingers
  obtain ⟨L₁, hL₁, hL₁P, A, Q, hQ, hQP, hQF, hw⟩ := exists_fingers_of_closure
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) F hP hbP
    (by rwa [hFu]) (by rwa [hFu]) (U := fun _ => U) fun y hy => ⟨hUo, hbU hy⟩
  set F₁ := F.comap (A.back 1) with hF₁
  set Q' := Q ∩ U
  have hwit : IsWitness F₁ G b Q' := isWitness_of_crossing (fun i e he => by
      obtain ⟨x, hx, y, hy, hyU, γ, hγU, h1, h2⟩ := hw i e he
      exact ⟨x, hx, y, ⟨hy, hyU⟩, γ, fun t h' => hγU t (hGu ▸ h'), h1, h2⟩) hjoin
  set c₁ : Fin n → Circle → S := fun i => A.map 1 ∘ c i with hc₁def
  have hc₁ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₁ i) := fun i =>
    (hc i).diffeomorph_comp (A.map 1)
  have hc₁d : Pairwise fun i j => Disjoint (range (c₁ i)) (range (c₁ j)) := fun i j hij => by
    simp only [hc₁def, range_comp]
    exact disjoint_image_of_injective (A.map 1).injective (hcd hij)
  have hF₁c : ∀ i, F₁.curve i = range (c₁ i) := fun i => by
    ext x
    show A.back 1 x ∈ F.curve i ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (c i u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  have hAP : ∀ z ∈ P, A.map 1 z = z := fun z hz =>
    A.map_eq_self 1 z fun h => disjoint_left.1 hL₁P h hz
  have hc₁P : ∀ i, range (c₁ i) ⊆ Pᶜ := by
    rintro i _ ⟨u, rfl⟩ hz
    exact disjoint_left.1 hPc hz
      (mem_iUnion.2 ⟨i, u, ((A.map 1).injective (hAP _ hz)).symm⟩)
  obtain ⟨L₂, hL₂, hcL₂, hL₂P⟩ := exists_compact_between
    (isCompact_iUnion fun i => isCompact_range (hc₁ i).isEmbedding.continuous) hP.isOpen_compl
    (iUnion_subset hc₁P)
  set K := Q' ∪ (interior L₂)ᶜ
  have hK : IsClosed K := (hQ.inter_of_left _).isClosed.union isOpen_interior.isClosed_compl
  have hPK : P ⊆ K := fun z hz => Or.inr fun h => hL₂P (interior_subset h) hz
  have hcK : ∀ i, Disjoint (range (c₁ i)) K := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ (hQ' | hL')
    · exact disjoint_left.1 hQF hQ'.1 (F₁.mem_union.2 ⟨i, hF₁c i ▸ mem_range_self u⟩)
    · exact hL' (hcL₂ (mem_iUnion.2 ⟨i, mem_range_self u⟩))
  -- the translation, transverse to the second system and to the curves in `E`
  obtain ⟨m, e, he, heE, hecov⟩ := hE L₂ hL₂
  obtain ⟨c', -, hc', -, -, hiso, htr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate hc₁ hc₁d hK hcK (b := Sum.elim a e)
      (Sum.forall.2 ⟨fun i => (ha i).contMDiff, he⟩)
  obtain ⟨D, hD, hD', hD0, hDfix, hDrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (avoid := K) hK hL₂ (fun x hx => interior_subset (by_contra fun h => hx (Or.inr h))) hiso
  have hsub₁ : (L₁ ∪ L₂)ᶜ ⊆ L₁ᶜ := compl_subset_compl.2 subset_union_left
  let B : AmbientIsotopy 𝓘(ℝ, ℂ) (L₁ ∪ L₂)ᶜ :=
    { map := D
      contMDiff_map := hD
      contMDiff_symm := hD'
      map_zero := hD0
      map_eq_self := fun t z hz =>
        hDfix t z (Or.inr fun h => hz (Or.inr (interior_subset h))) }
  obtain ⟨Φ, hΦ⟩ := (A.restrict hsub₁).exists_trans subset_rfl B
  refine ⟨L₁ ∪ L₂, hL₁.union hL₂, disjoint_union_left.2
    ⟨hL₁P, disjoint_left.2 fun z hz hzP => hL₂P hz hzP⟩, Φ, ?_⟩
  set c₂ : Fin n → Circle → S := fun i => D 1 ∘ c₁ i with hc₂def
  have hΦc : (fun i => Φ.map 1 ∘ c i) = c₂ := funext fun i => funext fun u => (hΦ (c i u)).1
  rw [hΦc]
  have hc₂ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₂ i) := fun i =>
    (hc₁ i).diffeomorph_comp (D 1)
  have hc₂d : Pairwise fun i j => Disjoint (range (c₂ i)) (range (c₂ j)) := fun i j hij => by
    simp only [hc₂def, range_comp]
    exact disjoint_image_of_injective (D 1).injective (hc₁d hij)
  have hc₂K : ∀ i, Disjoint (range (c₂ i)) K := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hm
    exact disjoint_left.1 (hcK i) (mem_range_self u)
      ((D 1).injective (hDfix 1 _ hm).symm ▸ hm)
  have hswap : ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have htr₂ : ∀ k j (s t : Circle), Sum.elim a e k s = c₂ j t →
      (conj (velocity (Sum.elim a e k) s) * velocity (c₂ j) t).im ≠ 0 := fun k j s t hst => by
    obtain ⟨l, hl⟩ : ∃ l, range (c' l) = range (c₂ j) := by
      obtain ⟨l, hl⟩ := hDrange.subset (mem_range_self j)
      exact ⟨l, hl.trans (range_comp (D 1) (c₁ j)).symm⟩
    refine transverse_of_range_eq_of_contMDiff ?_ (hc' l) (hc₂ j) hl.symm (fun s t h => ?_) hst
    · cases k
      exacts [(ha _).contMDiff, he _]
    · rw [hswap]
      exact neg_ne_zero.2 (htr l k t s h.symm)
  have hcr : HeegaardFloer.CurveFamily.Crosses a c₂ := fun i j s t hst =>
    htr₂ (Sum.inl i) j s t hst
  refine ⟨hcr, ?_, fun i s hs => ?_⟩
  swap
  · rw [show Φ.map 1 (c i s) = c₂ i s from (hΦ (c i s)).1] at hs ⊢
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 (hecov ⟨hs, interior_subset (by_contra fun h =>
      disjoint_left.1 (hc₂K i) (mem_range_self s) (Or.inr h))⟩)
    refine ⟨e k, he k, heE k, t, ht, ?_⟩
    rw [show Φ.map 1 ∘ c i = c₂ i from congrFun hΦc i]
    exact htr₂ (Sum.inr k) i t s ht
  -- the witness follows
  let g : unitInterval → S ≃ₜ S := fun t => (D (t : ℝ)).symm.toHomeomorph
  have hg0 : ∀ x, g 0 x = x := fun x => (D (0 : ℝ)).toEquiv.symm_apply_eq.2 (hD0 x).symm
  have hgfix : ∀ x ∈ K, ∀ t, g t x = x := fun x hx t =>
    (D (t : ℝ)).toEquiv.symm_apply_eq.2 (hDfix t x hx).symm
  have hbQK : b ∪ Q' ⊆ K := union_subset (hbP.trans hPK) subset_union_left
  have hw₂ : IsWitness (F₁.comap (g 1)) G b Q' := by
    have h := IsWitness.move (F := F₁) (G := G) (e := g) (e' := fun _ => Homeomorph.refl S)
      (hD'.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      continuous_snd (fun y hy t => ⟨hgfix y (hbQK hy) t, rfl⟩) 0 1 (by
        rw [F₁.comap_eq_self hg0, G.comap_eq_self fun _ => rfl]
        exact hwit)
    rwa [G.comap_eq_self fun _ => rfl] at h
  have hF₂c : range (F₁.comap (g 1)).curve = range (range ∘ c₂) :=
    congrArg range (funext fun i => by
      show g 1 ⁻¹' F₁.curve i = _
      rw [hF₁c]
      show _ = range ((D 1 : S → S) ∘ c₁ i)
      rw [range_comp (D 1) (c₁ i)]
      show (D ((1 : unitInterval) : ℝ)).symm.toHomeomorph ⁻¹' _ = _
      rw [Set.Icc.coe_one]
      exact ((D 1).toEquiv.image_eq_preimage_symm _).symm)
  have hu₂ : (F₁.comap (g 1)).union = circleSet c₂ := union_eq_circleSet hF₂c
  have hoff : ∀ y ∈ b ∪ Q', y ∉ circleSet a ∪ circleSet c₂ := by
    rintro y hy (h | h)
    · exact hy.elim (fun hb => hbU hb h) fun hq => hq.2 h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hc₂K i) hi (hbQK hy)
  have hc₂comp : ∀ x ∉ circleSet c₂, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c₂)ᶜ x := by
    intro x hx
    have hcs : circleSet c₂ = Φ.map 1 '' circleSet c := by
      rw [circleSet, circleSet, image_iUnion, ← hΦc]
      simp only [range_comp]
    rw [hcs] at hx ⊢
    obtain ⟨z, rfl⟩ := (Φ.map 1).surjective x
    obtain ⟨y, hy, hyC⟩ := hccomp z fun h => hx (mem_image_of_mem _ h)
    refine ⟨y, hy, ?_⟩
    rw [← Φ.map_eq_self 1 y (fun h => h.elim (fun h => disjoint_left.1 hL₁P h (hbP hy))
        fun h => hL₂P h (hbP hy)),
      show (Φ.map 1 '' circleSet c)ᶜ = Φ.map 1 '' (circleSet c)ᶜ from
        (image_compl_eq (Φ.map 1).bijective).symm]
    have hz : z ∈ (circleSet c)ᶜ := fun h => hx (mem_image_of_mem _ h)
    exact ((Φ.map 1).toHomeomorph.image_connectedComponentIn hz).subset (mem_image_of_mem _ hyC)
  have hfa := Diag.isCurveFamily_of_isSmoothEmbedding ha had
  have hfc := Diag.isCurveFamily_of_isSmoothEmbedding hc₂ hc₂d
  intro φ hφ hpos x hx
  rw [← hGu, ← hu₂] at hφ hpos hx
  refine eq_zero_of_isWitness hw₂.symm (fun y hy => ?_) (fun y hy => ?_) (fun p hp => ?_)
    ?_ hφ (fun q hq => hpos q ⟨mem_univ q, ?_⟩) hx.2 <;> rw [hu₂, hGu] at *
  · exact hoff y (Or.inl hy)
  · exact hoff y (Or.inr hy)
  · exact MOV.exists_isCrossingChart_of_crosses hfa hfc hcr hp
  · exact hc₂comp
  · exact hoff q (Or.inr hq)

end FarFloer.Isotopy

end
