/-
Regular families over the triangle with the vertices permuted.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts

/-!
# Turned families over the triangle

Near a family over the triangle whose rigid triangles are regular there are regular families with as
many of them in each class.  So a regular family for three families of circles gives one for the
families in the cyclic order, with the reversed paths at two of the vertices, which has as many
rigid triangles that miss the basepoint.

## Main results

* `FurtherProofs.ContactClass.exists_isRegularFamily_ncard_eq`: regular families near a given one.
* `FurtherProofs.ContactClass.exists_isRegularFamily_turn`: the family in the cyclic order.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped Manifold ENNReal ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)}
  {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}

/-- **Regular families near a given one** have as many rigid triangles in each class of bounded
multiplicities. -/
theorem exists_isRegularFamily_ncard_eq (H : IsTriangleSetting Δ J G₁ G₂ G₃) (m : Fin D.k)
    (hp : 2 < p) (hp' : p ≠ ⊤) {R : ℝ} (hR : 1 ≤ R) {K : D.FamilyOn}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) R K) {M : ℕ}
    (h0 : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)) :
    ∃ L, Δ.IsRegularFamily p J i j l L ∧ ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).ncard := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  have : Subsingleton (Fin D.k) := by rw [H.one]; infer_instance
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  let P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    ![J i j, J j l, J i l]
  have hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (P k) := by
    simp [P, Fin.forall_fin_succ, H.path₁, H.path₂, H.path₃]
  obtain ⟨O, hO, O', hO', h⟩ := exists_nhds_forall_generic hF (empty_subset _) i j l hR
    (fun k => isNearlySymmetricThrough_refl Δ (hP k)) (isTriangleFamilyThrough_refl Δ hK)
    (Z := fun L => ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).ncard)
    fun hlim => hlim.eventually_ncard_eq_of_le (T := fun _ : ℝ => D.Surface)
      (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil hp hp' m
      H.positive₁ H.positive₂ H.positive₃ h0
  have hV : (dataAt hF (mem_univ 0) (empty_subset _)).nearDiagonal = Δ.nearDiagonal := image_id _
  have hB' : (dataAt hF (mem_univ 0) (empty_subset _)).marked = Δ.marked := image_id _
  obtain ⟨L, hL, hcount⟩ := h 0 (mem_of_mem_nhds hO) (mem_univ _) P
    (fun k => by rw [hV]; exact hP k)
    (fun k => by rw [pullbackPath_refl]; exact mem_of_mem_nhds (hO' k)) _ (by
      rw [hV, hB']
      exact holdsForGenericTriangleFamily_isRegularFamily hij hjl hil hp hp' H.path₁ H.path₂
        H.path₃)
  rw [show pullbackFamily (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) ∞) L = L from
      funext fun z => congrFun (pullbackPath_refl fun _ => L z) 0] at hcount
  exact ⟨L, hL, hcount⟩

/-- **Regular families in the cyclic order** with as many triangles off the basepoint. -/
theorem exists_isRegularFamily_turn (H : IsTriangleSetting Δ J G₁ G₂ G₃) (hp : 2 < p)
    (hp' : p ≠ ⊤) {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) :
    ∃ L, Δ.IsRegularFamily p (turnPaths J l) l i j L ∧ ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃,
      Nat.card (MinusTriangle.LevelTriangle (D.curve l) (D.curve i) (D.curve j) (D.w m) L
          (swapGenerator v) x (swapGenerator y) 0) =
        Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K
          x y v 0) := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  have : Subsingleton (Fin D.k) := by rw [H.one]; infer_instance
  obtain ⟨hreg, R, hR, hfam⟩ := hK
  obtain ⟨M, hM⟩ := exists_bound_of_hasTriangleAntichain Δ H.one m hij hjl hil H.triangles 0
  have h0 : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) :=
    fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) hij hjl hil H.path₁
      H.path₂ H.path₃ (Δ.hasTriangleFredholmIndex hij hjl hil H.path₁ H.path₂ H.path₃ hp hp' R) hμ
        hreg hu, fun _ => hreg x.1 y.1 v.1 ψ u hu⟩
  obtain ⟨T, hT, hRT⟩ := ((eventually_moveEnds_rigid Δ H.path₁ H.path₂ H.path₃ hfam hR hij hjl hil m
    H.positive₁ H.positive₂ H.positive₃ hp hp' h0).and (eventually_gt_atTop R)).exists
  have hfam' := isTriangleFamily_rotateFamily_moveEnds Δ H.path₁ H.path₂ H.path₃ hfam hR hRT
  set F := moveEnds T (vertexPaths (J i j) (J j l) (J i l)) K
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F z q (F z q w) = -w := fun z hz =>
    (isNearlySymmetric_moveEnds Δ hfam hR hRT.le (mem_puncturedTriangle_of_mem_ball hz)).1.1 0
      (left_mem_Icc.2 zero_le_one)
  have hidx : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {μ : ℤ},
      IsTriangleIndex (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) (rotateClass ψ)
          μ ↔
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ :=
    isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl)
  obtain ⟨L, hL, hcount⟩ := exists_isRegularFamily_ncard_eq H.turn m hp hp' (R := T + 2)
    (by linarith) (M := M) (by rwa [turnPaths_self, turnPaths_self, turnPaths_of_ne J hil])
    fun v hv x hx y hy ψ' hψ' u hu μ hμ => by
      obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
      obtain ⟨w, rfl⟩ := rotateTriangle.surjective u
      have hw := (rotateTriangle_mem_triangleModuli_iff hsq).1 hu
      obtain ⟨hnn, hreg⟩ := (hT x hx _ hy _ hv ψ fun z hz k hk => hψ' z hz k
        (isTriangleMultiplicity_rotateClass_iff.2 hk)).1 w hw μ (hidx.1 hμ)
      exact ⟨hnn, fun h => isRegularTriangle_rotate_moveEnds Δ hij hjl hil H.path₁ H.path₂ H.path₃
        hfam hR hRT hp hp' hw (hreg h)⟩
  refine ⟨L, hL, fun x hx y hy v hv => ?_⟩
  have key : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity (D.w m) ψ 0 → Nonempty (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ ≃
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L (rotateClass ψ)) := fun ψ hψ hn => by
    by_cases hM' : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
    · obtain ⟨hfin, hL'⟩ := hcount (swapGenerator v) hv x hx (swapGenerator y) hy (rotateClass ψ)
        (fun z hz k hk => hM' z hz k (isTriangleMultiplicity_rotateClass_iff.1 hk)) (hidx.2 hψ)
      have := hfin.to_subtype
      have := (finite_triangleModuli_of_le Δ hij hjl hil (J₀ := ![J i j, J j l, J i l])
        (by simp [Fin.forall_fin_succ, H.path₁, H.path₂, H.path₃]) m hp hp' H.positive₁ H.positive₂
        H.positive₃ hfam h0 hx hy hv hM' hψ).to_subtype
      refine Finite.card_eq.1 (((hT x hx y hy v hv ψ hM').2 hψ).2.symm.trans (Eq.trans
        (congrArg ncard ?_) ((ncard_preimage_of_injective_subset_range rotateTriangle.injective
          fun u _ => rotateTriangle.surjective u).trans hL'.symm)))
      exact ext fun u => (rotateTriangle_mem_triangleModuli_iff hsq).symm
    · have h₁ : IsEmpty (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) := ⟨fun u => hM' (hM x hx y hy v hv ψ
        hψ ⟨0, by simp, hn⟩ (Δ.multiplicity_nonneg_of_trianglePoint hfam ψ ⟨⟨u.1, u.2⟩⟩))⟩
      obtain ⟨-, R', -, hL'⟩ := hL
      have h₂ : IsEmpty (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L (rotateClass ψ)) := ⟨fun u =>
        hM' (hM x hx y hy v hv ψ hψ ⟨0, by simp, hn⟩ fun z hz k hk =>
          Δ.multiplicity_nonneg_of_trianglePoint hL' (x := swapGenerator v) (y := x)
            (v := swapGenerator y) (rotateClass ψ) ⟨⟨u.1, u.2⟩⟩ z hz k
            (isTriangleMultiplicity_rotateClass_iff.2 hk))⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  refine (Nat.card_eq_of_bijective (fun t => ⟨⟨⟨rotateClass t.1.1.1, hidx.2 t.1.1.2⟩,
    (key t.1.1.1 t.1.1.2 t.2).some t.1.2⟩, isTriangleMultiplicity_rotateClass_iff.2 t.2⟩)
    ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨ψ, hψ⟩, u⟩, hn⟩ ⟨⟨⟨ψ', hψ'⟩, u'⟩, hn'⟩ e
    simp only [Subtype.mk.injEq, Sigma.mk.injEq] at e
    obtain rfl := bijective_rotateClass.1 e.1
    simpa using e
  · rintro ⟨⟨⟨ψ', hψ'⟩, u⟩, hn⟩
    obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
    have hμ := hidx.1 hψ'
    have hn' := isTriangleMultiplicity_rotateClass_iff.1 hn
    exact ⟨⟨⟨⟨ψ, hμ⟩, (key ψ hμ hn').some.symm u⟩, hn'⟩, by simp⟩

end FurtherProofs.ContactClass
