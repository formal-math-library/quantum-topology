/-
The entries of a network at the tetrahedra without strings.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.NetEntry

/-!
# Tetrahedra without strings

Where the edge across a triangle carries no strings, it has one junction at each label, and the
label is kept. Where the two vertices of a tetrahedron carry none, their states are kept. So a
network with strings at some of the triangles and tetrahedra alone connects two configurations
only if they agree at the others, and its entry is then a sum over the junctions at those
triangles of a product over those tetrahedra.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.extendJunctions`: junctions at some triangles,
  completed at the others.
* `LatticeConjectures.DualCellulation.Gluing.tetEntry`: the factor of a tetrahedron.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.networkOperator_configEquiv_idle`.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB FusionTheory

universe u v w

/-- Each face of a tetrahedron is in the pair of one of its vertices. -/
theorem exists_statePair_mem : ∀ pos i, ∃ s,
    (statePair pos s).1 = i ∨ (statePair pos s).2 = i := by
  decide

namespace Gluing

noncomputable section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet] {X : Tet ⊕ Tri → T.Obj}

omit [Fintype Tet] [DecidableEq Tet] in
/-- Junctions at the triangles with `P`, completed by given ones at the others. -/
def extendJunctions (P : Tri → Prop) [DecidablePred P] (j₀ : ∀ t, Junction T (X (.inr t)))
    (J : ∀ t : {t // P t}, Junction T (X (.inr t.1))) (t : Tri) : Junction T (X (.inr t)) :=
  if h : P t then J ⟨t, h⟩ else j₀ t

/-- The factor of a tetrahedron in the entry of a network between two configurations. -/
def tetEntry (K : BundleKernels G.dualMap G.dualBranching X) (p p' : Σ l, G.Coupons T l)
    (σ : Tet) (J : ∀ t, Junction T (X (.inr t))) : ℂ :=
  ∑ j : Junction T (X (.inl σ)),
    kernelEntry (G.vertexKernel K σ false) (tetState p.2 (σ, false))
        (tetState p'.2 (σ, false), j, J (G.face σ (statePair (G.pos σ) false).1),
          J (G.face σ (statePair (G.pos σ) false).2)) *
      kernelEntry (G.vertexKernel K σ true) (tetState p.2 (σ, true))
        (tetState p'.2 (σ, true), j, J (G.face σ (statePair (G.pos σ) true).1),
          J (G.face σ (statePair (G.pos σ) true).2))

/-- A non-zero factor fixes the labels of the junctions at the faces of its tetrahedron. -/
theorem labels_of_tetEntry_ne_zero {K : BundleKernels G.dualMap G.dualBranching X}
    {p p' : Σ l, G.Coupons T l} {σ : Tet} {J : ∀ t, Junction T (X (.inr t))}
    (h : G.tetEntry K p p' σ J ≠ 0) (i : Fin 4) :
    (J (G.face σ i)).1 = p'.1 (G.face σ i) ∧ (J (G.face σ i)).2.1 = p.1 (G.face σ i) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have key : ∀ s, ((J (G.face σ (statePair (G.pos σ) s).1)).1 =
          p'.1 (G.face σ (statePair (G.pos σ) s).1) ∧
        (J (G.face σ (statePair (G.pos σ) s).1)).2.1 =
          p.1 (G.face σ (statePair (G.pos σ) s).1)) ∧
      (J (G.face σ (statePair (G.pos σ) s).2)).1 =
          p'.1 (G.face σ (statePair (G.pos σ) s).2) ∧
        (J (G.face σ (statePair (G.pos σ) s).2)).2.1 =
          p.1 (G.face σ (statePair (G.pos σ) s).2) := by
    intro s
    obtain ⟨t1, t2, -⟩ := tetState_labels p.2 σ s
    obtain ⟨t1', t2', -⟩ := tetState_labels p'.2 σ s
    cases s
    · obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := labels_of_kernelEntry_ne_zero (left_ne_zero_of_mul hj)
      exact ⟨⟨h1.trans t1', h3.trans t1⟩, h2.trans t2', h4.trans t2⟩
    · obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := labels_of_kernelEntry_ne_zero (right_ne_zero_of_mul hj)
      exact ⟨⟨h1.trans t1', h3.trans t1⟩, h2.trans t2', h4.trans t2⟩
  obtain ⟨s, rfl | rfl⟩ := exists_statePair_mem (G.pos σ) i
  · exact (key s).1
  · exact (key s).2

variable [Fintype Tri] [DecidableEq Tri]

open Classical in
/-- **A network with strings at some triangles and tetrahedra alone.** The other triangles keep
their labels and the other tetrahedra their states; the entry is the sum over the junctions at
the former triangles of the product over the former tetrahedra. -/
theorem networkOperator_configEquiv_idle (K : BundleKernels G.dualMap G.dualBranching X)
    (p p' : Σ l, G.Coupons T l) (P : Tri → Prop) [DecidablePred P] (R : Tet → Prop)
    [DecidablePred R] (j₀ : ∀ t, Junction T (X (.inr t)))
    (hkeep : ∀ t, ¬P t → ∀ j : Junction T (X (.inr t)), j.1 = j.2.1)
    (hone : ∀ t, ¬P t → ∀ j j' : Junction T (X (.inr t)), j.2.1 = j'.2.1 → j = j')
    (hj₀ : ∀ t, ¬P t → (j₀ t).2.1 = p.1 t) (hface : ∀ σ, ¬R σ → ∀ i, ¬P (G.face σ i))
    (hinner : ∀ σ, ¬R σ → ∀ a, ∃! j : Junction T (X (.inl σ)), j.2.1 = a)
    (hidle : ∀ σ, ¬R σ → ∀ s y z, kernelEntry (G.vertexKernel K σ s) y z =
      if z.1 = y ∧ z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1
        then 1 else 0) :
    networkOperator G.dualMap G.dualBranching X K
        (EuclideanSpace.single (configEquiv T G p).1 1) (configEquiv T G p').1 =
      if (∀ t, ¬P t → p'.1 t = p.1 t) ∧
          ∀ σ, ¬R σ → ∀ s, tetState p'.2 (σ, s) = tetState p.2 (σ, s) then
        ∑ J : ∀ t : {t // P t}, Junction T (X (.inr t.1)),
          ∏ σ : {σ // R σ}, G.tetEntry K p p' σ.1 (extendJunctions P j₀ J)
      else 0 := by
  rw [G.networkOperator_configEquiv]
  change ∑ J : ∀ t, Junction T (X (.inr t)), ∏ σ, G.tetEntry K p p' σ J = _
  have hlab : ∀ J, ∏ σ, G.tetEntry K p p' σ J ≠ 0 →
      ∀ t, (J t).1 = p'.1 t ∧ (J t).2.1 = p.1 t := fun J hJ t => by
    obtain ⟨⟨σ, i⟩, hi⟩ := G.bijective_face.2 (t, true)
    obtain rfl : G.face σ i = t := congrArg Prod.fst hi
    exact G.labels_of_tetEntry_ne_zero
      (Finset.prod_ne_zero_iff.1 hJ σ (Finset.mem_univ σ)) i
  split_ifs with hA
  · obtain ⟨-, hst⟩ := hA
    refine (Fintype.sum_of_injective (extendJunctions P j₀) (fun J J' h => ?_) _ _
      (fun J hJ => by_contra fun h0 => hJ ?_) fun J => ?_).symm
    · funext t
      simpa [extendJunctions, dif_pos t.2] using congrFun h t.1
    · refine ⟨fun t => J t.1, funext fun t => ?_⟩
      by_cases ht : P t
      · exact dif_pos ht
      · exact (dif_neg ht).trans (hone t ht _ _ ((hj₀ t ht).trans (hlab J h0 t).2.symm))
    · rw [← Fintype.prod_subtype_mul_prod_subtype (p := R)
        (f := fun σ => G.tetEntry K p p' σ (extendJunctions P j₀ J)),
        Finset.prod_eq_one (s := (Finset.univ : Finset {σ // ¬R σ})) fun σ _ => ?_, mul_one]
      obtain ⟨σ, hσ⟩ := σ
      have hleg : ∀ i, (extendJunctions P j₀ J (G.face σ i)).2.1 = p.1 (G.face σ i) := fun i =>
        (congrArg (fun j : Junction T _ => j.2.1) (dif_neg (hface σ hσ i))).trans
          (hj₀ _ (hface σ hσ i))
      obtain ⟨j, hj, huniq⟩ := hinner σ hσ (p.2 σ).1
      rw [tetEntry, Finset.sum_eq_single j]
      · simp [hidle σ hσ, hst σ hσ, hj, hleg, (tetState_labels p.2 σ _).1,
          (tetState_labels p.2 σ _).2.1, (tetState_labels p.2 σ _).2.2]
      · intro j' _ hne
        refine mul_eq_zero_of_left ?_ _
        rw [hidle σ hσ, if_neg]
        exact fun h => hne (huniq j' (h.2.1.trans (tetState_labels p.2 σ false).2.2))
      · simp
  · refine Finset.sum_eq_zero fun J _ => by_contra fun h0 => hA ⟨fun t ht => ?_, fun σ hσ s => ?_⟩
    · exact ((hlab J h0 t).1.symm.trans (hkeep t ht (J t))).trans (hlab J h0 t).2
    · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (Finset.prod_ne_zero_iff.1 h0 σ (Finset.mem_univ σ))
      have h : kernelEntry (G.vertexKernel K σ s) (tetState p.2 (σ, s))
          (tetState p'.2 (σ, s), j, J (G.face σ (statePair (G.pos σ) s).1),
            J (G.face σ (statePair (G.pos σ) s).2)) ≠ 0 := by
        cases s
        exacts [left_ne_zero_of_mul hj, right_ne_zero_of_mul hj]
      rw [hidle σ hσ, ite_ne_right_iff] at h
      exact h.1.1

end

end Gluing

end LatticeConjectures.DualCellulation
