/-
Curves round a new hole in the skein module of the surface less this hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchHomotopy
import Canon.Lemmas.Skein.StripGraph.Reparam

/-!
# Curves round a new hole in the skein module

A banded graph with a single univalent vertex, which ends there at the rim of its surface, gets a
loop round a new hole.  In the skein module of the surface less this hole the states of the new
graph are those of the old one, continued by pictures of curves round the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSystem.mk_eq`: systems of loops that run round the hole in the
  same way have the same class.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.mk_eq_of_isArchPicture`: the class of a state continued by
  a picture.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.mk_eq_of_ring`: the class of a ring round the hole.
* `FurtherTheorems.GraphLikeBasis.exists_equiv_turnEnds`: the diagrams of the edge at the rim, seen in
  the chart.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology TopologicalSpace Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The loops under a framed link over a part of the surface. -/
theorem exists_loops_of_preimage {U : Opens F} {W : Set F} (hW : W ⊆ U)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (hL : (L : Set (U × ℝ)) = (Subtype.val ⁻¹' W) ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → F), (∀ i, Continuous (γ i)) ∧ (∀ i, Periodic (γ i) 1) ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) ∧ W = ⋃ i, range (γ i) := by
  obtain ⟨n, γ, h1, h2, h3, h4⟩ := StripGraph.exists_loops_of_framedLink hL
  refine ⟨n, fun i t => γ i t, fun i => continuous_subtype_val.comp (h1 i),
    fun i t => congrArg Subtype.val (h2 i t), fun i j s t h => h3 i j s t (Subtype.ext h), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (h4.subset (show (⟨x, hW hx⟩ : U) ∈ _ from hx))
    exact mem_iUnion.2 ⟨i, t, congrArg Subtype.val ht⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact h4.superset (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- The set of the plane under a framed link is compact. -/
theorem isCompact_of_preimage {U : Opens F} {W : Set F} (hW : W ⊆ U)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (hL : (L : Set (U × ℝ)) = (Subtype.val ⁻¹' W) ×ˢ Icc (-1 : ℝ) 1) : IsCompact W := by
  obtain ⟨n, γ, h1, h2, -, h3⟩ := exists_loops_of_preimage hW hL
  rw [h3]
  exact isCompact_iUnion fun i => (h2 i).compact_of_continuous one_ne_zero (h1 i)

variable {nV nE c : ℕ} {G : StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}
  {colour : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
  {τ : Equiv.Perm (Fin (colour h.1))}
  {δ₀ : Fin (colour h.1) ⊕ Bool × Fin c → Fin (colour h.1) ⊕ Bool × Fin c}
  {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c}

/-- **Systems of loops that run round the hole in the same way have the same class** in the skein
module of the surface less the hole. -/
theorem IsArchSystem.mk_eq {g g' : Bool × Fin c → F} {W W' : Set F}
    (hW : IsArchSystem G h X D τ δ₀ δ₁ g W) (hs : IsArchSite G h ρ X)
    (hW' : IsArchSystem G h X D τ δ₀ δ₁ g' W') (hδ₀ : Involutive δ₀) (hδ₀' : ∀ i, δ₀ i ≠ i)
    (hδ₁ : Involutive δ₁) (hδ₁' : ∀ i, δ₁ i ≠ i) {P : Bool × Fin c → ℝ → F}
    (hP : ∀ q, ContinuousOn (P q) (Icc 0 1) ∧
      MapsTo (P q) (Icc 0 1) (X '' archUpper ∩ X '' archLower) ∧ P q 0 = g q ∧ P q 1 = g' q)
    (o : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))) (R : Type*) [CommRing R] (A : Rˣ)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ)}
    (hL : (L : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' W) ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' W') ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' := by
  have hsub : ∀ {g : Bool × Fin c → F} {W : Set F}, IsArchSystem G h X D τ δ₀ δ₁ g W →
      W ⊆ punctured (X (3, 0)) := fun hW =>
    (hW.subset_iUnion hs).trans (iUnion_subset hs.archCell_subset)
  obtain ⟨n, γ, h1, h2, h3, h4⟩ := exists_loops_of_preimage (hsub hW) hL
  obtain ⟨n', γ', h1', h2', h3', h4'⟩ := exists_loops_of_preimage (hsub hW') hL'
  obtain ⟨φ, h5, h6, h7, h8⟩ := hW.exists_homotopy hs hW' hδ₀ hδ₀' hδ₁ hδ₁' hP h1 h2 h3 h4 h1' h2'
    h3' h4'
  exact mk_eq_of_homotopy o R A hL hL' h5 (fun x hx => h6 x hx) h7 h8

namespace IsArchSite

variable (hs : IsArchSite G h ρ X) {colour : Fin (nE + 1) → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
  {D₀ : ∀ e : Fin nE, TemperleyLiebB.Diagram (colour e.castSucc) (colour e.castSucc)}
  {τ : Equiv.Perm (Fin (colour h.1.castSucc))} {r : Bool → Fin (colour (Fin.last nE)) → ℝ}
  {M : Set (ℝ × ℝ)} {C Z : Set F}
include hs

/-- **A picture of curves round the hole** has the class of every state of the new graph which
joins the same ends. -/
theorem mk_eq_of_joinsEnds
    {δ₀ : Fin (colour h.1.castSucc) ⊕ Bool × Fin (colour (Fin.last nE)) →
      Fin (colour h.1.castSucc) ⊕ Bool × Fin (colour (Fin.last nE))}
    (hδ₀ : Involutive δ₀) (hδ₀' : ∀ i, δ₀ i ≠ i)
    (hZ : (archGraph hs.comp_archRaise).IsTangleState colour D Z)
    (hJ : IsCompact Z → JoinsEnds
      (Z ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ Z ∩ (X ∘ archRaise) '' archDisc)
      (farEnd G h (colour := fun e => colour e.castSucc) τ fun q =>
        (archGraph hs.comp_archRaise).endPoint colour (Fin.last nE) q.1 q.2) δ₀)
    (hC : G.IsTangleState (fun e => colour e.castSucc) D₀ C)
    (hD₀ : D₀ h.1 = TemperleyLiebB.Diagram.id _) (hD : ∀ e ≠ h.1, D₀ e = D e.castSucc)
    (hM : IsArchPicture δ₀ (D (Fin.last nE)).1 r M)
    (hτ : ∀ k, X (3 + 3 / 2 * cableCentre _ k, 4) =
      G.endPoint (fun e => colour e.castSucc) h.1 h.2 (τ k))
    (o : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))) (R : Type*) [CommRing R] (A : Rˣ)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ)}
    (hL : (L : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' Z) ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (punctured (X (3, 0)) × ℝ)) =
      (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' := by
  have hZp : Z ⊆ punctured (X (3, 0)) := by
    have h1 := support_archGraph_subset hs.comp_archRaise
    rw [comp_apply, archRaise_centre] at h1
    exact (subset_support_of_isTangleState hZ).trans h1
  have hCp : C ∪ X '' M ⊆ punctured (X (3, 0)) := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · rintro rfl
      exact hs.notMem_pointSurface (show (0 : ℝ) < 4 by norm_num) (hC.1 hx)
    · rcases hM.subset hp with h1 | h1
      · exact hs.archCell_subset (some none) (Or.inr ⟨p, h1, rfl⟩)
      · exact hs.archCell_subset none ⟨p, h1, rfl⟩
  have hCc : IsCompact C := by
    have h1 := (isCompact_of_preimage hCp hL').inter_right (isClosed_pointSurface G)
    rwa [hs.union_inter_pointSurface hC hM hτ] at h1
  have hZc := isCompact_of_preimage hZp hL
  refine (hs.isArchSystem_archGraph hZ hZc (hJ hZc)).mk_eq hs
    (hs.isArchSystem_union hC hCc hD₀ hD hM hτ) hδ₀ hδ₀' (D _).2.1 (D _).2.2.1
    (P := fun q t => X (archGate (fun b i => (1 - t) * archRadius (cableCentre _ i) + t * r b i) q))
    (fun q => ⟨?_, fun t ht => ?_, ?_, ?_⟩) o R A hL hL'
  · refine (hs.isRimChart.isOpenEmbedding.continuous.comp ?_).continuousOn
    obtain ⟨_ | _, i⟩ := q <;> simp only [archGate, if_true, if_false, Bool.false_eq_true] <;>
      fun_prop
  · have h1 := archRadius_mem (Ioo_subset_Icc_self (cableCentre_mem_Ioo q.2))
    have h2 := convex_Icc (21 / 20 : ℝ) (3 / 2) (x := archRadius (cableCentre _ q.2))
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ (hM.mem_Icc q.1 q.2) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
    have h3 := archGate_mem (q := q)
      (r := fun b i => (1 - t) * archRadius (cableCentre _ i) + t * r b i) h2
    exact ⟨⟨_, h3.1, rfl⟩, _, h3.2, rfl⟩
  · simp [hs.endPoint_last]
  · simp

section

variable (o : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))) (R : Type*) [CommRing R] (A : Rˣ)
  {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ)}
  (hL : (L : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' Z) ×ˢ Icc (-1 : ℝ) 1)
include hL

/-- **A picture of curves round the hole** has the class of every state of the new graph whose edge
at the rim joins its ends as the picture joins the strands and the gates. -/
theorem mk_eq_of_isArchPicture
    (hn : colour h.1.castSucc = colour (Fin.last nE) + colour (Fin.last nE))
    {E : TemperleyLiebB.Diagram (colour h.1.castSucc) (colour h.1.castSucc)}
    (hE : ∀ a, (D h.1.castSucc).1 (turnEnds h.2 τ a) = turnEnds h.2 τ (E.1 a))
    (hZ : (archGraph hs.comp_archRaise).IsTangleState colour D Z)
    (hC : G.IsTangleState (fun e => colour e.castSucc) D₀ C)
    (hD₀ : D₀ h.1 = TemperleyLiebB.Diagram.id _) (hD : ∀ e ≠ h.1, D₀ e = D e.castSucc)
    (hM : IsArchPicture (archPairing hn E.1) (D (Fin.last nE)).1 r M)
    (hτ : ∀ k, X (3 + 3 / 2 * cableCentre _ k, 4) =
      G.endPoint (fun e => colour e.castSucc) h.1 h.2 (τ k))
    (hL' : (L' : Set (punctured (X (3, 0)) × ℝ)) =
      (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' := by
  refine hs.mk_eq_of_joinsEnds (fun i => ?_) (fun i => ?_) hZ (fun hZc =>
    hs.comp_archRaise.joinsEnds_archDisc hZ hZc hn (fun k => ?_) hE) hC hD₀ hD hM hτ o R A hL hL'
  · simp [archPairing, Equiv.conj_apply, E.2.1]
  · intro h1
    rw [archPairing, Equiv.conj_apply, ← Equiv.eq_symm_apply] at h1
    exact E.2.2.1 _ h1
  · rw [comp_apply, archRaise_four, hτ]

/-- **A ring round the hole** has the class of every state of the new loop. -/
theorem mk_eq_of_ring {D : ∀ e, TemperleyLiebB.Diagram
      ((Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e)
      ((Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e)}
    {r : Bool → Fin 1 → ℝ}
    (hZ : (archGraph hs.comp_archRaise).IsTangleState (Pi.single (Fin.last nE) 1) D Z)
    (hM : IsArchPicture (n := 0) (Sum.map id (Prod.map not id)) Sum.swap r M)
    (hL' : (L' : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (X '' M)) ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' := by
  have h0 : ∀ e : Fin nE, (Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e.castSucc = 0 := fun e =>
    Pi.single_eq_of_ne (Fin.castSucc_ne_last e) 1
  have h1 : (Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) (Fin.last nE) = 1 :=
    Pi.single_eq_same _ _
  have hE : ∀ e : Fin nE,
      IsEmpty (Fin ((Pi.single (Fin.last nE) 1 : Fin (nE + 1) → ℕ) e.castSucc)) := fun e => by
    rw [h0]
    infer_instance
  have hswap : ∀ {c : ℕ} (_ : c = 1) (E : TemperleyLiebB.Diagram c c), E.1 = Sum.swap := by
    rintro c rfl E
    funext i
    have h2 := E.2.2.1 i
    rcases i with i | i <;> rcases h3 : E.1 _ with j | j <;> rw [h3] at h2
    · exact (h2 (congrArg _ (Subsingleton.elim _ _))).elim
    · exact congrArg _ (Subsingleton.elim _ _)
    · exact congrArg _ (Subsingleton.elim _ _)
    · exact (h2 (congrArg _ (Subsingleton.elim _ _))).elim
  have hcast : ∀ {n c : ℕ} (_ : n = 0) (hc : c = 1), IsArchPicture (n := n)
      (Sum.map id (Prod.map not id)) Sum.swap (fun b i => r b (Fin.cast hc i)) M := by
    rintro n c rfl rfl
    exact hM
  refine hs.mk_eq_of_joinsEnds (C := ∅) (τ := 1)
    (D₀ := update (fun e => D e.castSucc) h.1 (TemperleyLiebB.Diagram.id _))
    (δ₀ := Sum.map id (Prod.map not id)) (fun i => ?_) (fun i => ?_) hZ
    (fun _ => hs.comp_archRaise.joinsEnds_archDisc_ring hZ (h0 _) h1 1) ?_ (update_self ..)
    (fun e he => update_of_ne he ..) (hswap h1 (D _) ▸ hcast (h0 _) h1) (fun k => (hE _).elim k)
    o R A hL (hL'.trans (by rw [empty_union]))
  · rcases i with k | ⟨b, i⟩
    · rfl
    · exact congrArg (fun b => Sum.inr (b, i)) b.not_not
  · rcases i with k | ⟨b, i⟩
    · exact (hE _).elim k
    · simp
  · refine ⟨empty_subset _, fun e b => ?_, fun e x hx => hx.1.elim, fun v _ x hx => hx.1.elim⟩
    have := hE e
    rw [empty_inter, range_eq_empty]

end

end IsArchSite

open TemperleyLiebB in
/-- The diagrams of the edge at the rim, seen in the chart, have the same coefficients in the
Jones–Wenzl element. -/
theorem exists_equiv_turnEnds {n : ℕ} (b : Bool) {τ : Equiv.Perm (Fin n)}
    (hτ : τ = 1 ∨ τ = Fin.revPerm) : ∃ T : Diagram n n ≃ Diagram n n,
      (∀ D a, (T D).1 (turnEnds b τ a) = turnEnds b τ (D.1 a)) ∧
      ∀ {k : Type*} [CommRing k] {δ : k},
        (∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) → ∀ D,
          (TL.basis k δ n).repr (jonesWenzl k δ n) (T D) =
            (TL.basis k δ n).repr (jonesWenzl k δ n) D := by
  have h1 : ∀ a, turnEnds b τ a = (bif !b then Sum.swap else id) (Sum.map τ τ a) := fun a => by
    cases b <;> rfl
  have key : ∀ {k : Type _} [CommRing k] {δ : k},
      (∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) →
      ∃ T : Diagram n n ≃ Diagram n n,
        (∀ D a, (T D).1 (turnEnds b τ a) = turnEnds b τ (D.1 a)) ∧
        ∀ D, (TL.basis k δ n).repr (jonesWenzl k δ n) (T D) =
          (TL.basis k δ n).repr (jonesWenzl k δ n) D := fun hΔ => by
    obtain ⟨T, h2, h3⟩ := exists_equiv_diagram_reparam hΔ (!b) (σ := τ)
      (hτ.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
    exact ⟨T, fun D a => by rw [h1, h1, h2], h3⟩
  -- over the zero ring every element is a unit
  obtain ⟨T, h2, -⟩ := key (k := PUnit) (δ := 0) fun j _ => isUnit_of_subsingleton _
  refine ⟨T, h2, fun hΔ D => ?_⟩
  obtain ⟨T', h3, h4⟩ := key hΔ
  rw [← h4 D, show T D = T' D from Subtype.ext (funext fun a => ?_)]
  obtain ⟨a, rfl⟩ := (turnEnds b τ).surjective a
  rw [h2, h3]

end FurtherTheorems.GraphLikeBasis
