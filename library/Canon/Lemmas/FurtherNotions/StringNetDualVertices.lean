import Canon.Lemmas.BordismPresentation.StringNet.Closed.Resolution
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowAgree
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Flat.Basic

/-!
# String nets in two disjoint discs

The class of a coloured graph depends on its part in two disjoint discs only through the tensor
product of the two values.  So a vertex can be moved from one disc to the other through a sum over
dual bases, which is Lemma 3.6 of Kirillov's paper on string nets.

## Main results

* `FurtherNotions.StringNets.agreeOutside_of_isStar`: a piece with a common star.
* `FurtherNotions.StringNets.sum_smul_netClass_eq_zero_of_tmul`: relations of tensors.
* `FurtherNotions.StringNets.sum_netClass_dual_vertices`: the lemma.
-/

namespace FurtherNotions.StringNets

open CategoryTheory MonoidalCategory Set TensorProduct
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

section Stars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' U₀ : Set S} {h : ℂ → S} {Q : Set ℂ}

/-- **A piece with a common star is taken out of the set outside which two graphs agree.** -/
theorem agreeOutside_of_isStar (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q) {L : List (Leg C)}
    (hP : HasLegs G.toGraphData h Q L) (hP' : HasLegs G'.toGraphData h Q L)
    {v : Fin G.numVertices} {v' : Fin G'.numVertices} {m : ℂ}
    (he : G.ends v = L.map Leg.colour) (he' : G'.ends v' = L.map Leg.colour)
    (hc : G.vertexColour v ≫ castLine he = G'.vertexColour v' ≫ castLine he')
    (hs : G.IsStar h Q v m (L.map Leg.point)) (hs' : G'.IsStar h Q v' m (L.map Leg.point))
    {K : Set S} (hag : G.AgreeOutside G'.toGraphData (K ∪ h '' Q)) :
    G.AgreeOutside G'.toGraphData K := by
  refine agreeOutside_of_vertex G G' he he' hc hs hs' ?_
  have key : ∀ {V V' : Set S} (H : ColouredGraph C σ V) (H' : ColouredGraph C σ V')
      {u : Fin H.numVertices} {u' : Fin H'.numVertices}, H.ends u = L.map Leg.colour →
      H'.ends u' = L.map Leg.colour → ∀ (i : ℕ) (x : Fin H.numEdges × Bool) (z : ℂ),
      (H.halfEdges u)[i]? = some x → (L.map Leg.point)[i]? = some z →
      ∃ (j : ℕ) (x' : Fin H'.numEdges × Bool), (H'.halfEdges u')[j]? = some x' ∧
        (L.map Leg.point)[j]? = some z ∧ H'.colour x'.1 = H.colour x.1 ∧ x'.2 = x.2 := by
    intro V V' H H' u u' hu hu' i x z hx hz
    have e := congrArg (fun l => l[i]?) (hu.trans hu'.symm)
    simp only [GraphData.ends, List.getElem?_map, hx, Option.map_some] at e
    obtain ⟨x', hx', he'⟩ := Option.map_eq_some_iff.1 e.symm
    rw [Prod.mk.injEq] at he'
    exact ⟨i, x', hx', hz, he'⟩
  refine agreeOutside_of_piece G G' hd hQ hP hP' hag (union_subset_union_left _ subset_union_left)
    ?_ ?_ (fun e a b ha hb hab hin => isTraced_of_isStar G G' hd hQ hs hs' hP.nodup (.inr rfl)
      (fun i x z hx hz _ => key G G' he he' i x z hx hz) ha hb hab hin)
    (fun e a b ha hb hab hin => isTraced_of_isStar G' G hd hQ hs' hs hP.nodup (.inr rfl)
      (fun i x z hx hz _ => key G' G he' he i x z hx hz) ha hb hab hin)
  · rintro _ ⟨⟨w, rfl⟩, hw⟩
    rw [hs.2.2.2.2.2.1 w hw]
    exact .inr hs.2.2.2.1
  · rintro _ ⟨⟨w, rfl⟩, hw⟩
    rw [hs'.2.2.2.2.2.1 w hw]
    exact .inr hs'.2.2.2.1

end Stars

section Discs

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h h' : ℂ → S}

/-- Values in a disc that cancel give classes that cancel, for any finite family. -/
theorem sum_smul_netClass_eq_zero_of_fintype (hd : IsEmbeddedDisc σ U h) {J : Type*} [Fintype J]
    (x : J → k) (G : J → ColouredGraph C σ U) {L : List (Leg C)} (y : J → (𝟙_ C ⟶ legsObj L))
    (hy : ∀ j, HasValue (G j).toGraphData h unitSquare L (y j))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ j, x j • y j = 0) : ∑ j, x j • netClass k σ (Finsupp.single (G j) 1) = 0 := by
  have e := (Fintype.equivFin J).symm
  rw [← e.sum_comp] at h0 ⊢
  exact sum_smul_netClass_eq_zero hd (x ∘ e) (G ∘ e) (y ∘ e) (fun _ => hy _) (fun _ _ => ha _ _) h0

variable [T2Space S]

/-- **Values in two disjoint discs**: the classes of graphs that agree outside two disjoint discs
satisfy every relation of the tensors of their values in the two discs. -/
theorem sum_smul_netClass_eq_zero_of_tmul (hd : IsEmbeddedDisc σ U h) (hd' : IsEmbeddedDisc σ U h')
    (hdis : Disjoint (h '' unitSquare) (h' '' unitSquare)) {J : Type*} [Fintype J] (x : J → k)
    (G : J → ColouredGraph C σ U) {L L' : List (Leg C)} (y : J → (𝟙_ C ⟶ legsObj L))
    (z : J → (𝟙_ C ⟶ legsObj L'))
    (hy : ∀ j, HasValue (G j).toGraphData h unitSquare L (y j))
    (hz : ∀ j, HasValue (G j).toGraphData h' unitSquare L' (z j))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare ∪ h' '' unitSquare))
    (h0 : ∑ j, x j • y j ⊗ₜ[k] z j = 0) :
    ∑ j, x j • netClass k σ (Finsupp.single (G j) 1) = 0 := by
  -- the relation of the tensors comes from relations of the values in the second disc
  obtain ⟨n, a, e, hye, hrel⟩ : TensorProduct.VanishesTrivially k (fun j => x j • z j) y := by
    refine TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective k
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) ?_
    have := congrArg (TensorProduct.comm k _ _) h0
    simpa [map_sum, TensorProduct.smul_tmul'] using this
  -- one vertex in the first disc, with any colour
  have hsq : IsClosed (h '' unitSquare) := (isCompact_unitSquare.image_of_continuousOn
    (continuousOn_disc hd)).isClosed
  have hlegs := fun j => hasLegs_of_hasValue (G j) hd (hy j) isPiece_unitSquare
  choose R v E hR hag hstar using fun (j : J) (b : 𝟙_ C ⟶ legsObj L) =>
    exists_replacement (G := G j) hd isPiece_unitSquare (hlegs j) squareCentre_mem_interior b
  have hval : ∀ j b, HasValue (R j b).toGraphData h unitSquare L b := fun j b => by
    obtain ⟨he, hc⟩ := (hR j b).colour_new
    have := HasValue.vertex _ _ he (hstar j b)
    rwa [hc] at this
  have hself : ∀ (H : ColouredGraph C σ U) K, H.AgreeOutside H.toGraphData K := agreeOutside_self
  have hsum : ∀ j, netClass k σ (Finsupp.single (G j) 1) =
      ∑ l, a j l • netClass k σ (Finsupp.single (R j (e l)) 1) := fun j => by
    have := sum_smul_netClass_eq_zero_of_fintype hd (J := Option (Fin n))
      (fun o => o.elim (-1) (a j)) (fun o => o.elim (G j) fun l => R j (e l))
      (fun o => o.elim (y j) e) (by rintro (_ | l); exacts [hy j, hval _ _])
      (by
        rintro (_ | l) (_ | l')
        exacts [hself _ _, hag _ _, ⟨(hag _ _).2, (hag _ _).1⟩,
          AgreeOutside.trans ⟨(hag _ _).2, (hag _ _).1⟩ (hag _ _)])
      (by simp [Fintype.sum_option, hye j])
    simpa [Fintype.sum_option, neg_add_eq_zero] using this
  have hzero : ∀ l, ∑ j, (a j l * x j) • netClass k σ (Finsupp.single (R j (e l)) 1) = 0 :=
    fun l => by
    refine sum_smul_netClass_eq_zero_of_fintype hd' _ _ z (fun j =>
      hasValue_of_agreeOutside hsq (hag j _) (hz j) isPiece_unitSquare hdis.symm) (fun i j => ?_)
      (by simpa [mul_smul] using hrel l)
    obtain ⟨he, hc⟩ := (hR i (e l)).colour_new
    obtain ⟨he', hc'⟩ := (hR j (e l)).colour_new
    have hmono : ∀ j, (G j).AgreeOutside (R j (e l)).toGraphData
        (h '' unitSquare ∪ h' '' unitSquare) := fun j =>
      agreeOutside_mono subset_union_left (hag j _)
    refine agreeOutside_of_isStar _ _ hd isPiece_unitSquare
      (hasLegs_of_hasValue _ hd (hval _ _) isPiece_unitSquare)
      (hasLegs_of_hasValue _ hd (hval _ _) isPiece_unitSquare) he he' (hc.trans hc'.symm)
      (hstar _ _) (hstar _ _) ?_
    rw [union_comm]
    exact AgreeOutside.trans ⟨(hmono i).2, (hmono i).1⟩ (AgreeOutside.trans (ha i j) (hmono j))
  simp only [hsum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => by simpa [mul_comm] using hzero l

end Discs

section Dual

open TensorNetwork StateSum

/-- **A morphism moves from one factor to the other through dual bases**: with dual families of
`B ⟶ I` and `I ⟶ B` and of `A ⟶ I` and `I ⟶ A`, a morphism `Φ : A ⟶ B` composed into the first
tensor of the one is `Φ` composed into the second tensor of the other. -/
theorem sum_comp_tmul_eq_sum_tmul_comp {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {A B I : C} (Φ : A ⟶ B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → (B ⟶ I)} {g : ι → (I ⟶ B)}
    (hfg : IsDualPair (tracePairing tr I B) g f) {f' : κ → (A ⟶ I)} {g' : κ → (I ⟶ A)}
    (hfg' : IsDualPair (tracePairing tr I A) g' f') :
    ∑ t, (Φ ≫ f t) ⊗ₜ[k] g t = ∑ u, f' u ⊗ₜ[k] (g' u ≫ Φ) := by
  have h₁ : ∀ t, (Φ ≫ f t) ⊗ₜ[k] g t = ∑ u, tr I (g' u ≫ Φ ≫ f t) • f' u ⊗ₜ[k] g t := fun t => by
    conv_lhs => rw [← hfg'.2 (Φ ≫ f t)]
    simp only [tracePairing_apply, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  have h₂ : ∀ u, f' u ⊗ₜ[k] (g' u ≫ Φ) = ∑ t, tr I (g' u ≫ Φ ≫ f t) • f' u ⊗ₜ[k] g t := fun u => by
    conv_lhs => rw [← hfg.1 (g' u ≫ Φ)]
    simp only [tracePairing_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Category.assoc]
  simp only [h₁, h₂]
  exact Finset.sum_comm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Gluing along the common legs is composition. -/
theorem glueLines_unbend_unbend {X Y I : List (C × Bool)} (φ : lineObj X ⟶ lineObj Y)
    (ψ : lineObj Y ⟶ lineObj I) :
    glueLines (oppositeLine X) Y I (linePairing.unbend φ) (linePairing.unbend ψ) =
      linePairing.unbend (φ ≫ ψ) := by
  refine (glueLines_eq _ _ _ _ _ rfl (by simp) (by simp)).trans ?_
  erw [LetterPairing.bend_unbend, Category.assoc, inWord_comp]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h h' : ℂ → S}

/-- **Lemma 3.6 of Kirillov**: in two disjoint discs, a vertex coloured by `Φ` that is joined to
one of two vertices coloured by dual bases can be moved to the disc of the other, where it is
joined to the other vertex; the dual bases are then those of the other colour. -/
theorem sum_netClass_dual_vertices (hd : IsEmbeddedDisc σ U h) (hd' : IsEmbeddedDisc σ U h')
    (hdis : Disjoint (h '' unitSquare) (h' '' unitSquare)) {X Y I : List (C × Bool)}
    (Φ : lineObj X ⟶ lineObj Y) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → (lineObj Y ⟶ lineObj I)} {g : ι → (lineObj I ⟶ lineObj Y)}
    (hfg : IsDualPair (tracePairing (scalarTraceForm k) (lineObj I) (lineObj Y)) g f)
    {f' : κ → (lineObj X ⟶ lineObj I)} {g' : κ → (lineObj I ⟶ lineObj X)}
    (hfg' : IsDualPair (tracePairing (scalarTraceForm k) (lineObj I) (lineObj X)) g' f')
    {L L' : List (Leg C)} (hL : oppositeLine X ++ I = L.map Leg.colour)
    (hL' : oppositeLine I ++ Y = L'.map Leg.colour) {G₀ : GraphData C S}
    (G : ι → ColouredGraph C σ U) (G' : κ → ColouredGraph C σ U)
    (hG : ∀ t, HasValue (G t).toGraphData h unitSquare L (glueLines (oppositeLine X) Y I
      (linePairing.unbend Φ) (linePairing.unbend (f t)) ≫ castLine hL))
    (hGg : ∀ t, HasValue (G t).toGraphData h' unitSquare L'
      (linePairing.unbend (g t) ≫ castLine hL'))
    (hG' : ∀ u, HasValue (G' u).toGraphData h unitSquare L
      (linePairing.unbend (f' u) ≫ castLine hL))
    (hGg' : ∀ u, HasValue (G' u).toGraphData h' unitSquare L' (glueLines (oppositeLine I) X Y
      (linePairing.unbend (g' u)) (linePairing.unbend Φ) ≫ castLine hL'))
    (ha : ∀ t, (G t).AgreeOutside G₀ (h '' unitSquare ∪ h' '' unitSquare))
    (ha' : ∀ u, (G' u).AgreeOutside G₀ (h '' unitSquare ∪ h' '' unitSquare)) :
    ∑ t, netClass k σ (Finsupp.single (G t) 1) = ∑ u, netClass k σ (Finsupp.single (G' u) 1) := by
  simp only [glueLines_unbend_unbend] at hG hGg'
  have hag : ∀ j : ι ⊕ κ, (Sum.elim G G' j).AgreeOutside G₀ (h '' unitSquare ∪ h' '' unitSquare) :=
    fun j => by cases j; exacts [ha _, ha' _]
  let b : ∀ {A B : List (C × Bool)} {M : List (C × Bool)}, oppositeLine A ++ B = M →
      ((lineObj A ⟶ lineObj B) →ₗ[k] (𝟙_ C ⟶ lineObj M)) := fun e =>
    { toFun := fun φ => linePairing.unbend φ ≫ castLine e
      map_add' := fun φ ψ => by
        rw [LetterPairing.unbend_add]
        exact Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c φ => by
        rw [LetterPairing.unbend_smul]
        exact Linear.smul_comp _ _ _ _ _ _ }
  have key := sum_smul_netClass_eq_zero_of_tmul hd hd' hdis
    (Sum.elim (fun _ => (1 : k)) fun _ => -1) (Sum.elim G G')
    (Sum.elim (fun t => b hL (Φ ≫ f t)) fun u => b hL (f' u))
    (Sum.elim (fun t => b hL' (g t)) fun u => b hL' (g' u ≫ Φ))
    (by rintro (t | u); exacts [hG t, hG' u]) (by rintro (t | u); exacts [hGg t, hGg' u])
    (fun i j => AgreeOutside.trans (hag i) ⟨(hag j).2, (hag j).1⟩) (by
      have := congrArg (TensorProduct.map (b hL) (b hL')) (sum_comp_tmul_eq_sum_tmul_comp
        (scalarTraceForm k) Φ hfg hfg')
      simpa [Fintype.sum_sum_type, map_sum, ← sub_eq_add_neg, sub_eq_zero] using this)
  simpa [Fintype.sum_sum_type, ← sub_eq_add_neg, sub_eq_zero] using key

end Dual

end FurtherNotions.StringNets
