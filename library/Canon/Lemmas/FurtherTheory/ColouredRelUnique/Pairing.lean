/-
The pairing of a tangle state in a disc is forced.
-/
import Canon.Lemmas.Skein.StripGraph.StateUnique

/-!
# Forced pairing of tangle states

At a vertex which is not a point a tangle state joins the ends of the cables in pairs from two
half-edges.  Two components with linked ends would meet, as do their small connected open
neighbourhoods in the disc.  So the pairing is noncrossing and hence unique.  No smoothness of
the state is used, only that it is compact.

## Main results

* `FurtherTheory.ColouredRelUnique.component_inter_vertexPoints_eq`: in a disc two tangle states
  pair the ends in the same way.
* `FurtherTheory.ColouredRelUnique.component_inter_diagramPoint_eq`: in a strip two tangle states
  with the same diagram pair the ends in the same way.
-/

open scoped Manifold ContDiff
open Set Metric Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- The nearest point of the closed unit disc. -/
def toDisc (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

/-- The nearest point lies in the disc. -/
theorem toDisc_mem (z : ℂ) : toDisc z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, toDisc, norm_smul, norm_inv,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
    inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_one]
  exact le_max_right _ _

/-- The nearest point is no further than a point of the disc. -/
theorem dist_toDisc_le {x : ℂ} (hx : ‖x‖ ≤ 1) (z : ℂ) : dist (toDisc z) z ≤ dist z x := by
  rcases le_total ‖z‖ 1 with h | h
  · simp [toDisc, max_eq_left h]
  · have h0 : 0 < ‖z‖ := zero_lt_one.trans_le h
    have h1 : toDisc z - z = (‖z‖⁻¹ - 1) • z := by rw [toDisc, max_eq_right h, sub_smul, one_smul]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonpos (by
      rw [sub_nonpos]; exact inv_le_one_of_one_le₀ h)]
    have h2 : -(‖z‖⁻¹ - 1) * ‖z‖ = ‖z‖ - 1 := by field_simp; ring
    rw [h2, dist_eq_norm]
    linarith [norm_sub_norm_le z x]

/-- Connected compact subsets of the closed disc which join linked pairs of points of the circle
meet. -/
theorem inter_nonempty_of_linked {u a b c d : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : ((u * c).arg - (u * a).arg) * ((u * c).arg - (u * b).arg) *
      (((u * d).arg - (u * a).arg) * ((u * d).arg - (u * b).arg)) < 0)
    {K L : Set ℂ} (hK : IsPreconnected K) (hL : IsPreconnected L) (hKc : IsCompact K)
    (hLc : IsCompact L) (hKd : K ⊆ closedBall 0 1) (hLd : L ⊆ closedBall 0 1) (hKa : a ∈ K)
    (hKb : b ∈ K) (hLc' : c ∈ L) (hLd' : d ∈ L) : (K ∩ L).Nonempty := by
  by_contra hne
  have hdj : Disjoint K L := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  obtain ⟨δ, hδ, hsep⟩ := hdj.exists_thickenings hKc hLc.isClosed
  have hnear : ∀ M : Set ℂ, M ⊆ closedBall 0 1 → IsPreconnected M → ∀ p ∈ M,
      ∃ M' : Set ℂ, IsPathConnected M' ∧ M ⊆ M' ∧ M' ⊆ closedBall 0 1 ∧
        M' ⊆ thickening δ M := by
    intro M hM hMc p hp
    have hball : thickening (δ / 2) M = ⋃ x ∈ M, ball x (δ / 2) := thickening_eq_biUnion_ball
    have hconn : IsConnected (thickening (δ / 2) M) := by
      refine ⟨⟨p, self_subset_thickening (by positivity) M hp⟩, ?_⟩
      refine isPreconnected_of_forall p fun y hy => ?_
      obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
      refine ⟨M ∪ ball x (δ / 2), union_subset (self_subset_thickening (by positivity) M) ?_,
        Or.inl hp, Or.inr hxy, hMc.union x hx (mem_ball_self (by positivity))
          (convex_ball x _).isPreconnected⟩
      rw [hball]
      exact subset_biUnion_of_mem (u := fun x => ball x (δ / 2)) hx
    have hc : Continuous toDisc :=
      ((continuous_const.max continuous_norm).inv₀ fun z =>
        (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id
    refine ⟨toDisc '' thickening (δ / 2) M,
      (isOpen_thickening.isConnected_iff_isPathConnected.1 hconn).image hc,
      fun x hx => ⟨x, self_subset_thickening (by positivity) M hx, ?_⟩,
      image_subset_iff.2 fun z _ => toDisc_mem z, ?_⟩
    · simp [toDisc, max_eq_left (mem_closedBall_zero_iff.1 (hM hx))]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.1 hz
      refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
      linarith [dist_triangle (toDisc z) z x,
        dist_toDisc_le (mem_closedBall_zero_iff.1 (hM hx)) z]
  obtain ⟨K', hK', hKK', hK'd, hK'δ⟩ := hnear K hKd hK a hKa
  obtain ⟨L', hL', hLL', hL'd, hL'δ⟩ := hnear L hLd hL c hLc'
  obtain ⟨z, hzK, hzL⟩ := Skein.inter_nonempty_of_linked hu ha hb hc hd h hK' hL' hK'd hL'd
    (hKK' hKa) (hKK' hKb) (hLL' hLc') (hLL' hLd')
  exact disjoint_left.1 hsep (hK'δ hzK) (hL'δ hzL)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C C' : Set F}

/-- A tangle state contains the ends of the strands. -/
theorem endPoint_mem (hC : G.IsTangleState colour D C) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) : G.endPoint colour e b k ∈ C :=
  ((hC.2.1 e b).symm ▸ mem_range_self k :
    G.endPoint colour e b k ∈ C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1).1

/-- In a strip a tangle state joins the ends as its diagram does. -/
theorem component_inter_eq_pair (hC : G.IsTangleState colour D C) (e : Fin nE)
    (c : Fin (colour e) ⊕ Fin (colour e)) :
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.diagramPoint colour e c) ∩
        range (G.diagramPoint colour e) =
      {G.diagramPoint colour e c, G.diagramPoint colour e ((D e).1 c)} := by
  have hmem : G.diagramPoint colour e c ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rcases c with k | k
    · exact ⟨endPoint_mem hC e false k, G.endPoint_mem_strip colour e false k⟩
    · exact ⟨endPoint_mem hC e true k, G.endPoint_mem_strip colour e true k⟩
  obtain ⟨a, ha⟩ := hC.2.2.1 e _ hmem
  have hc : G.diagramPoint colour e c ∈
      ({G.diagramPoint colour e a, G.diagramPoint colour e ((D e).1 a)} : Set F) :=
    ha ▸ ⟨mem_connectedComponentIn hmem, mem_range_self c⟩
  rcases hc with h | h
  · obtain rfl := G.diagramPoint_injective colour e h
    exact ha
  · have hca : c = (D e).1 a := G.diagramPoint_injective colour e h
    have hac : (D e).1 c = a := hca ▸ (D e).2.1 a
    rw [ha, hac, ← hca, pair_comm]

/-- In a strip two tangle states with the same diagram pair the ends in the same way. -/
theorem component_inter_diagramPoint_eq (hC : G.IsTangleState colour D C)
    (hC' : G.IsTangleState colour D C') (e : Fin nE) {p : F}
    (hp : p ∈ range (G.diagramPoint colour e)) :
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) p ∩
        range (G.diagramPoint colour e) =
      connectedComponentIn (C' ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) p ∩
        range (G.diagramPoint colour e) := by
  obtain ⟨c, rfl⟩ := hp
  rw [component_inter_eq_pair hC, component_inter_eq_pair hC']

/-- The partner of an end in a disc, and pairs do not cross. -/
theorem exists_partner [T2Space F] (hC : G.IsTangleState colour D C) (hCc : IsCompact C)
    {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1) {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.disc v)
    (hnorm : ∀ h ∈ G.halfEdges v, ∀ k, ‖Function.invFunOn φ (closedBall 0 1)
      (G.endPoint colour h.1 h.2 k)‖ = 1) {u : ℂ} (hu : ‖u‖ = 1)
    {key : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → ℝ}
    (hkey : ∀ i, key i = (u * Function.invFunOn φ (closedBall 0 1)
      (G.endPoint colour i.1.1.1 i.1.1.2 i.2)).arg) (hkinj : Function.Injective key) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ (∀ i, (f i).1 ≠ i.1) ∧
      (∀ i, connectedComponentIn (C ∩ G.disc v) (G.endPoint colour i.1.1.1 i.1.1.2 i.2) ∩
          G.vertexPoints colour v =
        {G.endPoint colour i.1.1.1 i.1.1.2 i.2,
          G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2}) ∧
      ∀ a c, c ≠ a → c ≠ f a → 0 < (key c - key a) * (key c - key (f a)) *
        ((key (f c) - key a) * (key (f c) - key (f a))) := by
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → F := fun i =>
    G.endPoint colour i.1.1.1 i.1.1.2 i.2
  have hpt : Function.Injective pt := by
    rintro ⟨⟨h, hh⟩, k⟩ ⟨⟨h', hh'⟩, k'⟩ he
    obtain ⟨he1, he2⟩ := (G.endPoint_eq_iff colour).1 he
    obtain rfl : h = h' := he1
    obtain rfl := Fin.ext he2
    rfl
  have hptP : ∀ i, pt i ∈ G.vertexPoints colour v := fun i => ⟨i.1.1, i.1.2, i.2, rfl⟩
  have hptK : ∀ i, pt i ∈ C ∩ G.disc v := fun i =>
    ⟨endPoint_mem hC _ _ _, (Finset.mem_filter.1 i.1.2).2 ▸ G.strip_end_mem_disc i.1.1.1 i.1.1.2
      (Ioo_subset_Icc_self (cableCentre_mem_Ioo i.2))⟩
  have hex : ∀ i, ∃ j : Σ h : G.halfEdges v, Fin (colour h.1.1), j.1 ≠ i.1 ∧
      connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v = {pt i, pt j} := by
    intro i
    obtain ⟨h, hh, h', hh', hne, k, k', hk⟩ := hC.2.2.2 v hv _ (hptK i)
    have hmem : pt i ∈ ({G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'} : Set F) :=
      hk ▸ ⟨mem_connectedComponentIn (hptK i), hptP i⟩
    rcases hmem with h1 | h1
    · refine ⟨⟨⟨h', hh'⟩, k'⟩, fun he => hne ?_, by rw [hk, h1]⟩
      exact ((G.endPoint_eq_iff colour).1 h1).1.symm.trans (congrArg Subtype.val he).symm
    · refine ⟨⟨⟨h, hh⟩, k⟩, fun he => hne ?_, by rw [hk, mem_singleton_iff.1 h1, pair_comm]⟩
      exact (congrArg Subtype.val he).trans ((G.endPoint_eq_iff colour).1 h1).1
  choose f hf1 hf2 using hex
  have hcompf : ∀ i, connectedComponentIn (C ∩ G.disc v) (pt (f i)) =
      connectedComponentIn (C ∩ G.disc v) (pt i) := fun i => by
    have h : pt (f i) ∈ connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v :=
      (hf2 i).symm ▸ mem_insert_of_mem _ rfl
    exact (connectedComponentIn_eq h.1).symm
  have hff : ∀ i, f (f i) = i := fun i => by
    have h : pt (f (f i)) ∈ ({pt i, pt (f i)} : Set F) := by
      rw [← hf2 i, ← hcompf i, hf2 (f i)]
      exact mem_insert_of_mem _ rfl
    rcases h with h | h
    · exact hpt h
    · exact absurd (congrArg Sigma.fst (hpt h)) (hf1 (f i))
  refine ⟨f, hff, hf1, hf2, fun a c hca hcfa => ?_⟩
  have hSc : IsCompact (C ∩ G.disc v) :=
    hCc.inter_right (him ▸ ((isCompact_closedBall _ _).image_of_continuousOn hφ).isClosed)
  have hsub : ∀ i, connectedComponentIn (C ∩ G.disc v) (pt i) ⊆ φ '' closedBall 0 1 := fun i =>
    ((connectedComponentIn_subset _ _).trans inter_subset_right).trans him.superset
  have hχc := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hφ hinj
  rcases lt_trichotomy 0 ((key c - key a) * (key c - key (f a)) *
      ((key (f c) - key a) * (key (f c) - key (f a)))) with h | h | h
  · exact h
  · rcases mul_eq_zero.1 h.symm with h | h <;> rcases mul_eq_zero.1 h with h | h
    · exact absurd (hkinj (sub_eq_zero.1 h)) hca
    · exact absurd (hkinj (sub_eq_zero.1 h)) hcfa
    · exact absurd (by rw [← hkinj (sub_eq_zero.1 h), hff]) hcfa
    · exact absurd (by rw [← hff c, hkinj (sub_eq_zero.1 h), hff]) hca
  · exfalso
    simp only [hkey] at h
    have hball : ∀ i, χ '' connectedComponentIn (C ∩ G.disc v) (pt i) ⊆ closedBall 0 1 := by
      rintro i _ ⟨x, hx, rfl⟩
      exact Function.invFunOn_mem (hsub i hx)
    have hcpt : ∀ i, IsCompact (connectedComponentIn (C ∩ G.disc v) (pt i)) := fun i => by
      have : CompactSpace (C ∩ G.disc v : Set F) := isCompact_iff_compactSpace.1 hSc
      rw [connectedComponentIn_eq_image (hptK i)]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hpre : ∀ i, IsPreconnected (χ '' connectedComponentIn (C ∩ G.disc v) (pt i)) := fun i =>
      isPreconnected_connectedComponentIn.image χ (hχc.mono (hsub i))
    have hKc : ∀ i, IsCompact (χ '' connectedComponentIn (C ∩ G.disc v) (pt i)) := fun i =>
      (hcpt i).image_of_continuousOn (hχc.mono (hsub i))
    have hnorm' : ∀ i, ‖χ (pt i)‖ = 1 := fun i => hnorm i.1.1 i.1.2 i.2
    have hin : ∀ i, χ (pt i) ∈ χ '' connectedComponentIn (C ∩ G.disc v) (pt i) ∧
        χ (pt (f i)) ∈ χ '' connectedComponentIn (C ∩ G.disc v) (pt i) := fun i =>
      ⟨mem_image_of_mem _ (mem_connectedComponentIn (hptK i)),
        mem_image_of_mem _ (((hf2 i).symm ▸ mem_insert_of_mem _ rfl :
          pt (f i) ∈ connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v).1)⟩
    obtain ⟨z, ⟨x, hx, rfl⟩, y, hy, hyx⟩ := inter_nonempty_of_linked hu (hnorm' a)
      (hnorm' (f a)) (hnorm' c) (hnorm' (f c)) h (hpre a) (hpre c) (hKc a) (hKc c) (hball a)
      (hball c) (hin a).1 (hin a).2 (hin c).1 (hin c).2
    have hxy : y = x := by
      rw [← Function.invFunOn_eq (hsub c hy), ← Function.invFunOn_eq (hsub a hx)]
      exact congrArg φ hyx
    subst hxy
    have heq : connectedComponentIn (C ∩ G.disc v) (pt a) =
        connectedComponentIn (C ∩ G.disc v) (pt c) :=
      (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
    have hc : pt c ∈ ({pt a, pt (f a)} : Set F) := by
      rw [← hf2 a, heq]
      exact ⟨mem_connectedComponentIn (hptK c), hptP c⟩
    rcases hc with h1 | h1
    · exact hca (hpt h1)
    · exact hcfa (hpt h1)

/-- **In a disc the pairing of a tangle state is forced.** -/
theorem component_inter_vertexPoints_eq [T2Space F]
    {D' : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} (hC : G.IsTangleState colour D C)
    (hC' : G.IsTangleState colour D' C') (hCc : IsCompact C) (hCc' : IsCompact C') {v : Fin nV}
    (hv : (G.halfEdges v).card ≠ 1) {p : F} (hp : p ∈ G.vertexPoints colour v) :
    connectedComponentIn (C ∩ G.disc v) p ∩ G.vertexPoints colour v =
      connectedComponentIn (C' ∩ G.disc v) p ∩ G.vertexPoints colour v := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
  obtain ⟨u, hu, hkinj, hcon, -⟩ := G.exists_vertex_key colour hφ hinj him hd
  have hnorm := G.norm_endPoint_eq_one colour him hd
  obtain ⟨f, hff, hf1, hf2, hfc⟩ :=
    exists_partner hC hCc hv hφ hinj him hnorm hu (fun _ => rfl) hkinj
  obtain ⟨f', hff', hf1', hf2', hfc'⟩ :=
    exists_partner hC' hCc' hv hφ hinj him hnorm hu (fun _ => rfl) hkinj
  obtain rfl : f = f' := noncrossing_matching_unique (grp := Sigma.fst) hkinj hcon
    exists_fst_eq_of_four hff hf1 hfc hff' hf1' hfc'
  obtain ⟨h, hh, k, rfl⟩ := hp
  exact (hf2 ⟨⟨h, hh⟩, k⟩).trans (hf2' ⟨⟨h, hh⟩, k⟩).symm

end FurtherTheory.ColouredRelUnique

end
