/-
The circle round a hole and the graph-like elements with points do not depend on the choices.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Final
import Canon.Lemmas.FurtherTheory.GraphLike.Link

/-!
# Independence of the choices in the graph-like elements with points

A band at the height `3/4` is the translate of a band at height zero, and translating closed
bands to that height beside a fixed squeezed link is linear on the relative skein module without
points.  So the action of the circle round a hole depends only on the element of the loop
coloured one, which is unique.  Hence a graph-like element with points is unique.

## Main results

* `FurtherTheory.exists_linearMap_pushIntoRest`.
* `FurtherTheory.isLoopAction_unique`.
* `FurtherTheory.isRelGraphLikeElement_unique`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheory

open Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] [BoundarylessManifold I W]
  {o : Manifold.Orientation I W} {N N' : Set W} {k : ℕ} {ξ : Fin 0 → ℝ → W} {ξ' : Fin k → ℝ → W}
  {f : W → W} {n₀ m₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → W} {a₀ : Fin m₀ → ℝ × ℝ → W}

/-- **Pushing closed links beside a fixed relative link** is linear: the rest may have
rectangles. -/
theorem exists_linearMap_pushIntoRest (hf : ContMDiff I I ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv I I f x)) (ho : o.Preserves o f)
    (hint : ∀ x ∈ interior N, f x ∈ interior N') (h₀ : IsRelBandSystem I N' ξ' b₀ a₀)
    (hdisj : Disjoint (f '' interior N) (bandSet b₀ ∪ arcSet a₀)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ T : RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ' R A, ∀ L, IsRelLink I N ξ L →
      T (RelSkeinModule.mk o N ξ R A L) =
        RelSkeinModule.mk o N' ξ' R A (f '' L ∪ (bandSet b₀ ∪ arcSet a₀)) := by
  obtain ⟨⟨δ, hδ, h₀⟩, ht⟩ := h₀
  have key : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
      IsRelBandSystem I N ξ b a →
      IsRelBandSystem I N' ξ' (Fin.append (fun i p => f (b i p)) b₀) a₀ ∧
        bandSet (Fin.append (fun i p => f (b i p)) b₀) ∪ arcSet a₀ =
          f '' (bandSet b ∪ arcSet a) ∪ (bandSet b₀ ∪ arcSet a₀) := by
    intro n m b a h
    rw [isRelBandSystem_fin_zero_iff] at h
    have hsub : f '' bandSet b ⊆ f '' interior N :=
      image_mono fun x ⟨i, s, t, ht, he⟩ => he ▸ h.2.1 i s t ht
    have hset : bandSet (fun i p => f (b i p)) = f '' bandSet b := bandSet_comp ..
    refine ⟨⟨⟨δ, hδ, h₀.append_bands (h.1.comp_of_injOn hf hinj.injOn (fun x _ => hd x)
      fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun i s t ht => hint _ (h.2.1 i s t ht)) ?_⟩, ht⟩, ?_⟩
    · rw [hset]
      exact hdisj.mono_left hsub
    · rw [bandSet_append, union_assoc, hset, union_arcSet_eq h]
  have hlink : ∀ L, IsRelLink I N ξ L →
      IsRelLink I N' ξ' (f '' L ∪ (bandSet b₀ ∪ arcSet a₀)) := by
    rintro _ ⟨n, m, b, a, hp, rfl⟩
    exact ⟨_, _, _, _, (key hp).1, (key hp).2.symm⟩
  refine ⟨RelSkeinModule.lift
    (fun L => RelSkeinModule.mk o N' ξ' R A (f '' L ∪ (bandSet b₀ ∪ arcSet a₀)))
    (fun L L' h => ?_) (fun Lp L0 Li h => ?_) (fun L L' h => ?_),
    fun _ hL => RelSkeinModule.lift_mk _ _ _ _ hL⟩
  · obtain ⟨n, m, b, a, hb, -, hp, rfl, rfl⟩ := h
    refine RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N' ξ' R A
      ⟨n + n₀, m₀, fun u => Fin.append (fun i p => f (b u i p)) b₀, fun _ => a₀, fun i => ?_,
        fun j => (h₀.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
        fun u hu => (key (hp u hu)).1, (key (hp 0 (left_mem_Icc.2 zero_le_one))).2.symm,
        (key (hp 1 (right_mem_Icc.2 zero_le_one))).2.symm⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact hf.comp (hb i)
    | right i =>
      simp only [Fin.append_right]
      exact (h₀.1.1 i).comp contDiff_snd.contMDiff
  · obtain ⟨h0, hi, φ, hφ, hball, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
    have := isEmpty_rectangles (isRelBandSystem_fin_zero_iff.1 hp)
    have hU : Disjoint (f '' (φ '' standardBall)) (bandSet b₀ ∪ arcSet a₀) :=
      hdisj.mono_left (image_mono hball)
    have hinter : ∀ S, (f '' S ∪ (bandSet b₀ ∪ arcSet a₀)) ∩ f '' (φ '' standardBall) =
        f '' (S ∩ φ '' standardBall) := fun S => by
      rw [union_inter_distrib_right, ← image_inter hinj, hU.symm.inter_eq, union_empty]
    have hdiff : ∀ S, (f '' S ∪ (bandSet b₀ ∪ arcSet a₀)) \ f '' (φ '' standardBall) =
        f '' (S \ φ '' standardBall) ∪ (bandSet b₀ ∪ arcSet a₀) := fun S => by
      rw [union_sdiff_distrib, ← image_sdiff hinj, hU.symm.sdiff_eq_left]
    have hstrip : ∀ σ, IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip (Fin.append (fun i p => f (b i p)) b₀) (f ∘ φ) σ ∨
          IsArcCrossStrip a₀ (f ∘ φ) σ := by
      rintro σ (hσ | ⟨j, -⟩)
      · exact Or.inl (hσ.comp_append f b₀)
      · exact isEmptyElim j
    refine RelSkeinModule.mk_eq_of_isRelSkeinTriple o N' ξ' R A ⟨hlink _ h0, hlink _ hi, f ∘ φ,
      hφ.comp hf hinj ho, ?_, ⟨_, _, _, _, (key hp).1, ?_, hstrip _ hover, hstrip _ hunder⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp', rfl⟩
      exact hint _ (hball ⟨p, hp', rfl⟩)
    · rw [(key hp).2, hLp]
    · rw [image_comp, image_comp, hinter, e1]
    · rw [image_comp, image_comp, hinter, e2]
    · rw [image_comp, image_comp, hinter, e3]
    · rw [image_comp, hdiff, hdiff, e4]
    · rw [image_comp, hdiff, hdiff, e5]
  · obtain ⟨hL, hL', φ, hφ, hball, hdis, rfl⟩ := h
    refine RelSkeinModule.mk_eq_of_isRelTrivialUnion o N' ξ' R A
      ⟨hlink _ hL, hlink _ hL', f ∘ φ, hφ.comp hf hinj ho, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp', rfl⟩
      exact hint _ (hball ⟨p, hp', rfl⟩)
    · rw [image_comp, disjoint_union_right]
      exact ⟨(disjoint_image_iff hinj).2 hdis, hdisj.mono_left (image_mono hball)⟩
    · rw [image_comp, image_union, union_right_comm]

end General

section Surface

open WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g k : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ} {P : Set F} {ξ : Fin k → ℝ → F × ℝ}

/-- A parametrisation of a relative link with points at height zero, squeezed, parametrises the
squeezed link. -/
theorem isRelLinkParam_squeeze (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ b a) :
    IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i p => squeezeBelow (b i p)) (fun j p => squeezeBelow (a j p)) := by
  refine h.comp_left (Height.contMDiff_prodMap_id contDiff_div_four)
    (injective_id.prodMap (Height.injective_of_deriv_pos deriv_div_four_pos)).injOn
    (fun x _ => Height.injective_mfderiv_prodMap_id
      (contDiff_div_four.differentiable (by simp) _) (deriv_div_four_pos _).ne')
    (fun x hx hx' => mem_diff_regionBoundary_of_boundaryless.2 (squeeze_mem_interior
      (mem_diff_regionBoundary_of_boundaryless.1 ⟨h.subset hx, hx'⟩)))
    (fun x hx hx' => ?_) fun i t ht _ _ => Prod.ext rfl (by simp [squeezeBelow, hξ i t ht])
  obtain ⟨i, t, ht, rfl⟩ : ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ξ i t = x := by
    rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
    · exact absurd hx' (mem_diff_regionBoundary_of_boundaryless.2 (h.2.1 i s t ht)).2
    · obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
      have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      rcases (h.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2.1 hx' with rfl | rfl
      · exact ⟨i, -t, ⟨neg_le_neg ht'.2, neg_le.1 ht'.1⟩, ((hi t ht').1).symm⟩
      · exact ⟨i', t, ht', ((hi t ht').2).symm⟩
  rw [show squeezeBelow (ξ i t) = ξ i t from Prod.ext rfl (by simp [squeezeBelow, hξ i t ht])]
  exact ⟨h.subset hx, hx'⟩

/-- The bands of a relative link with points at height zero, squeezed, are the bands of the squeezed
link. -/
theorem isRelBandSystem_squeeze (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelBandSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ b a) :
    IsRelBandSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i p => squeezeBelow (b i p)) (fun j p => squeezeBelow (a j p)) := by
  obtain ⟨⟨δ, hδ, hp⟩, ht⟩ := h
  have hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i (δ i * t)).2 = 0 := fun i t ht =>
    hξ i _ (abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht))
  refine ⟨⟨δ, hδ, isRelLinkParam_squeeze hξ' hp⟩, ht.comp_left hp.2.2.1
    (Height.contMDiff_prodMap_id contDiff_div_four)
    (Height.contMDiff_prodMap_id (contDiff_const.mul contDiff_id)) leftInverse_squeeze
    fun j q hq hq1 => eventually_mem_regionBoundary ?_⟩
  obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
  obtain ⟨s, t⟩ := q
  have h0 : (a j (s, t)).2 = 0 := by
    rcases hq1 with h3 | h3 <;> simp only at h3 <;> subst h3
    · rw [(hi t hq.2).1]
      exact hξ' i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
    · rw [(hi t hq.2).2]
      exact hξ' i' _ hq.2
  show (a j (s, t)).2 / 4 = 0
  rw [h0, zero_div]

/-- The translate to height zero of a flat closed band at the height `3/4`. -/
theorem isRelLinkParam_translate {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (hc : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ) c a)
    (h : bandSet c ∪ arcSet a ⊆ univ ×ˢ {3 / 4}) :
    IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ)
      (fun i p => Prod.map id (fun r : ℝ => 8 * (r - 3 / 4)) (c i p))
      (fun j p => Prod.map id (fun r : ℝ => 8 * (r - 3 / 4)) (a j p)) := by
  have hd : ContDiff ℝ ∞ fun r : ℝ => 8 * (r - 3 / 4) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hpos : ∀ r : ℝ, 0 < deriv (fun r : ℝ => 8 * (r - 3 / 4)) r := fun r => by simp
  have := isEmpty_rectangles hc
  refine hc.comp_left (Height.contMDiff_prodMap_id hd)
    (injective_id.prodMap (Height.injective_of_deriv_pos hpos)).injOn
    (fun x _ => Height.injective_mfderiv_prodMap_id (hd.differentiable (by simp) _) (hpos _).ne')
    (fun x hx hx' => mem_diff_regionBoundary_of_boundaryless.2 ?_)
    (fun x hx hx' => ?_) fun i => i.elim0
  · have hx0 := mem_diff_regionBoundary_of_boundaryless.1 ⟨hc.subset hx, hx'⟩
    rw [interior_prod_eq, interior_Icc] at hx0 ⊢
    refine ⟨hx0.1, ?_⟩
    simp [show x.2 = 3 / 4 from (h hx).2]
  · rw [union_arcSet_eq hc] at hx
    obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact absurd hx' (mem_diff_regionBoundary_of_boundaryless.2 (hc.2.1 i s t ht)).2

/-- The translate of a band of a loop action is the element of the loop coloured one. -/
theorem exists_translate_isColouredRelSkein {i : Fin g}
    (hloop : G.ends (loop i) false = G.ends (loop i) true)
    {D : ∀ e, TemperleyLiebB.Diagram ((Pi.single (loop i) 1 : Fin nE → ℕ) e)
      ((Pi.single (loop i) 1 : Fin nE → ℕ) e)} {C : Set F} {Z : Set (F × ℝ)}
    (hC : G.IsTangleState (Pi.single (loop i) 1) D C) (hZ : Z ⊆ univ ×ˢ {3 / 4})
    (hZC : IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ) Z (C ×ˢ {3 / 4})) :
    ∃ Z₀, IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
        (Fin.elim0 : Fin 0 → ℝ → F × ℝ) Z₀ ∧
      Prod.map id (fun r : ℝ => 3 / 4 + r / 8) '' Z₀ = Z ∧
      G.IsColouredRelSkein o A (Pi.single (loop i) 1) (Fin.elim0 : Fin 0 → ℝ → F × ℝ)
        (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
          (Fin.elim0 : Fin 0 → ℝ → F × ℝ) ℂ A Z₀) := by
  obtain ⟨-, n, m, c, a, hc, rfl, hK⟩ := hZC
  let ψ : F × ℝ → F × ℝ := Prod.map id fun r => 8 * (r - 3 / 4)
  have hp := isRelLinkParam_translate hc hZ
  have hset : bandSet (fun i p => ψ (c i p)) ∪ arcSet (fun j p => ψ (a j p)) =
      ψ '' (bandSet c ∪ arcSet a) := by
    rw [image_union, bandSet_comp, arcSet_map]
  have hlink : IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ) (ψ '' (bandSet c ∪ arcSet a)) :=
    ⟨_, _, _, _, isRelBandSystem_fin_zero_iff.2 hp, hset.symm⟩
  have hle : ∀ e, (Pi.single (loop i) 1 : Fin nE → ℕ) e ≤ 1 := fun e => by
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have := fun e => subsingleton_diagram (hle e)
  refine ⟨_, hlink, ?_, ?_, fun _ => ψ '' (bandSet c ∪ arcSet a),
    fun D' => ⟨?_, C, Subsingleton.elim D D' ▸ hC, hlink, n, m, _, _, hp, hset.symm, ?_⟩, ?_⟩
  · rw [image_image]
    refine (image_congr fun x _ => ?_).trans (image_id _)
    exact Prod.ext rfl (show 3 / 4 + 8 * (x.2 - 3 / 4) / 8 = x.2 by ring)
  · have : IsEmpty (Σ h : G.pointEnds, Fin ((Pi.single (loop i) 1 : Fin nE → ℕ) h.1.1)) := by
      refine ⟨fun ⟨⟨h, hh⟩, j⟩ => ?_⟩
      have hne : h.1 ≠ loop i := fun he => by
        have hcard : (G.halfEdges (G.ends h.1 h.2)).card = 1 := (Finset.mem_filter.1 hh).2
        have hv : G.ends h.1 h.2 = G.ends (loop i) false := by
          rw [he]; cases h.2 <;> simp [hloop]
        rw [hv] at hcard
        have hm : ∀ b, (loop i, b) ∈ G.halfEdges (G.ends (loop i) false) := fun b => by
          simp only [StripGraph.halfEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          cases b <;> simp [hloop]
        exact absurd (congrArg Prod.snd
          (Finset.card_le_one.1 hcard.le _ (hm false) _ (hm true))) (by simp)
      exact absurd j.2 (by simp [hne])
    exact ⟨Equiv.equivOfIsEmpty _ _, fun i => i.elim0⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_univ _, show 8 * (x.2 - 3 / 4) = 0 by rw [show x.2 = 3 / 4 from (hZ hx).2]; ring⟩
  · have hψ : C ×ˢ ({0} : Set ℝ) = ψ '' (C ×ˢ {3 / 4}) := by
      simp [ψ, Set.prodMap_image_prod]
    rw [hψ, hK]
    ext y
    constructor
    · rintro ⟨x, ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩, rfl⟩
      exacts [Or.inl ⟨i, s, rfl⟩, Or.inr ⟨j, s, h0, h1, rfl⟩]
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
      exacts [⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨j, s, h0, h1, rfl⟩, rfl⟩]
  · rw [Fintype.sum_subsingleton _ D,
      Finset.prod_eq_one fun e _ => repr_jonesWenzl_le_one _ (hle e) _, one_smul]

/-- **The circle round a hole has one action.** -/
theorem isLoopAction_unique (hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ j t).2 = 0) {i : Fin g}
    (hloop : G.ends (loop i) false = G.ends (loop i) true)
    {T T' : Module.End ℂ (RelSkeinModule (thickenedOrientation o)
      (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A)}
    (hT : IsLoopAction G loop o A ξ i T) (hT' : IsLoopAction G loop o A ξ i T') : T = T' := by
  obtain ⟨D, C, Z, hC, hZ, hZC, hT⟩ := hT
  obtain ⟨D', C', Z', hC', hZ', hZC', hT'⟩ := hT'
  obtain ⟨Z₀, hZ₀, rfl, hy⟩ := exists_translate_isColouredRelSkein hloop hC hZ hZC (o := o) (A := A)
  obtain ⟨Z₀', hZ₀', rfl, hy'⟩ :=
    exists_translate_isColouredRelSkein hloop hC' hZ' hZC' (o := o) (A := A)
  refine RelSkeinModule.hom_ext fun L hL => ?_
  rw [hT L hL, hT' L hL]
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have h₀ := isRelBandSystem_squeeze hξ hp
  have hd : ContDiff ℝ ∞ fun r : ℝ => 3 / 4 + r / 8 :=
    contDiff_const.add (contDiff_id.div_const 8)
  have hpos : ∀ r : ℝ, 0 < deriv (fun r : ℝ => 3 / 4 + r / 8) r := fun r => by simp
  have hset : bandSet (fun i p => squeezeBelow (b i p)) ∪ arcSet (fun j p => squeezeBelow (a j p))
      = squeezeBelow '' (bandSet b ∪ arcSet a) := by
    rw [image_union, bandSet_comp, arcSet_map]
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_pushIntoRest (o := thickenedOrientation o)
    (N := G.pointSurface ×ˢ Icc (-1 : ℝ) 1) (ξ := (Fin.elim0 : Fin 0 → ℝ → F × ℝ))
    (Height.contMDiff_prodMap_id hd)
    (injective_id.prodMap (Height.injective_of_deriv_pos hpos))
    (fun _ => Height.injective_mfderiv_prodMap_id (hd.differentiable (by simp) _) (hpos _).ne')
    (thickenedOrientation_preserves_prodMap_id o (hd.differentiable (by simp)) hpos)
    (fun x hx => by
      rw [interior_prod_eq, interior_Icc] at hx ⊢
      exact ⟨hx.1, by simp; linarith [hx.2.1], by simp; linarith [hx.2.2]⟩)
    h₀ (by
      rw [hset, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have h1 := (interior_subset hx).2.1
      have h2 := (hp.1.choose_spec.2.subset hy).2.2
      have := congrArg Prod.snd he
      simp [squeezeBelow] at this
      linarith) ℂ A
  rw [union_comm _ (Prod.map id _ '' Z₀), union_comm _ (Prod.map id _ '' Z₀'), ← hset,
    ← hΨ _ hZ₀, ← hΨ _ hZ₀',
    ColouredRelUnique.isColouredRelSkein_unique o A _ hy hy']

/-- **A graph-like element with points is unique.** -/
theorem isRelGraphLikeElement_unique
    {σ : Fin nE → ℕ}
    {x x' : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement G loop o A σ ξ x) (hx' : IsRelGraphLikeElement G loop o A σ ξ x') :
    x = x' := by
  obtain ⟨⟨-, -, hshape⟩, T, y, hT, hy, rfl⟩ := hx
  obtain ⟨-, T', y', hT', hy', rfl⟩ := hx'
  have hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ j t).2 = 0 := fun j t ht => by
    obtain ⟨φ, hφ⟩ := hy.1
    obtain ⟨s, -, hs⟩ := hφ j
    rw [hs t ht]
  have hTT : T = T' := funext fun i =>
    isLoopAction_unique hξ ((hshape.2.1 _).2 (mem_range_self i)) (hT i) (hT' i)
  rw [hTT, ColouredRelUnique.isColouredRelSkein_unique o A _ hy hy']

end Surface

end FurtherTheory

end
