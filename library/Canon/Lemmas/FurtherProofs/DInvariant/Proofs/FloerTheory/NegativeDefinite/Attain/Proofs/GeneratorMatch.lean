import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLocalRegion
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Generators matched through the cores

Let `Mu` carry the crossings of every lower circle with every core onto those with its copy, as
`FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.exists_coreMatch` gives. A generator
`x` of the lower circles with the cores and the meridian, with vertices `P` and permutation `τ`, and
a crossing `q` of the lower circle `τ.symm (last)` with the last middle circle give a middle
generator: `q` on that circle and `Mu` of the other vertices. Every middle generator comes so, once
for each crossing of its last lower circle with the meridian.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_vertices`: vertices of a generator
  and their permutation.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_matchedGenerator`: the middle
  generator of `x` and `q`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eq_of_matched_eq`: it determines `q` and
  `x` off the last circle.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.existsUnique_matched`: every middle
  generator comes so. -/

open scoped Manifold

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}

/-- **The vertices of a generator** lie one on each lower circle and, up to a permutation, one on
each circle of the other family. -/
theorem exists_vertices {B : Fin (t + 1) → Circle → S}
    (x : ↥(HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ B))) :
    ∃ (P : Fin (t + 1) → S) (τ : Equiv.Perm (Fin (t + 1))),
      x.1 = SymmetricProductSpace.mk P ∧ ∀ k, P k ∈ range (F.lower k) ∩ range (B (τ k)) := by
  obtain ⟨P, hP, he⟩ := x.2.1
  obtain ⟨P', hP', he'⟩ := x.2.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P' P).1 (he'.trans he.symm)
  exact ⟨P, τ, he.symm, fun k => ⟨hP k, by rw [hτ]; exact hP' (τ k)⟩⟩

variable [RiemannSurface S] [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ} {Mu : S → S}
  {P P' : Fin (t + 1) → S} {τ τ' : Equiv.Perm (Fin (t + 1))} {v v' : S}

omit [RiemannSurface S] [Nonempty S] in
/-- The matched vertices lie on the lower circles and on the middle ones. -/
theorem matched_mem
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      MapsTo Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
        (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)))
    (hP : ∀ k, P k ∈ range (F.lower k) ∩ range (F.meridianSystem (τ k)))
    (hv : v ∈ range (F.lower (τ.symm (Fin.last t))) ∩
      range (F.middleSystem hε hε' (Fin.last t))) (k : Fin (t + 1)) :
    update (Mu ∘ P) (τ.symm (Fin.last t)) v k ∈
      range (F.lower k) ∩ range (F.middleSystem hε hε' (τ k)) := by
  rcases eq_or_ne k (τ.symm (Fin.last t)) with rfl | hk
  · rwa [update_self, τ.apply_symm_apply]
  · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 fun h => hk (τ.eq_symm_apply.2 h)
    rw [update_of_ne hk, comp_apply, ← hi]
    exact hMu k i (hi ▸ hP k)

/-- **The middle generator of `x` and a crossing on the last middle circle**, with the local
triangles of the other vertices. -/
theorem exists_matchedGenerator (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
          (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)) ∧
        ∀ p ∈ range (F.lower k) ∩ range (F.meridianSystem i.castSucc),
          F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc p
            (F.band i (0, 0)) (Mu p))
    (hP : ∀ k, P k ∈ range (F.lower k) ∩ range (F.meridianSystem (τ k)))
    (hv : v ∈ range (F.lower (τ.symm (Fin.last t))) ∩
      range (F.middleSystem hε hε' (Fin.last t))) :
    ∃ z : (F.quadruple h hS hc).Generator 0 2,
      z.1 = SymmetricProductSpace.mk (update (Mu ∘ P) (τ.symm (Fin.last t)) v) ∧
      ∀ k (i : Fin t), τ k = i.castSucc →
        F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc (P k)
          (F.band i (0, 0)) (update (Mu ∘ P) (τ.symm (Fin.last t)) v k) := by
  have hV := matched_mem (fun k i => (hMu k i).1.mapsTo) hP hv
  set V := update (Mu ∘ P) (τ.symm (Fin.last t)) v
  refine ⟨⟨SymmetricProductSpace.mk V, ⟨V, fun k => (hV k).1, rfl⟩, V ∘ τ.symm,
    fun (j : Fin (t + 1)) => ?_, ?_⟩, rfl, fun k i hk => ?_⟩
  · have := (hV (τ.symm j)).2
    rw [τ.apply_symm_apply] at this
    exact this
  · exact (SymmetricProductSpace.mk_eq_mk_iff V (V ∘ τ.symm)).2 ⟨τ.symm, rfl⟩ |>.symm
  · have hne : k ≠ τ.symm (Fin.last t) := fun e =>
      Fin.castSucc_ne_last i (hk ▸ τ.eq_symm_apply.1 e)
    show F.HasLocalTriangle _ _ ε k i.castSucc (P k) _ (update (Mu ∘ P) (τ.symm (Fin.last t)) v k)
    rw [update_of_ne hne, comp_apply]
    exact (hMu k i).2 _ (hk ▸ hP k)

omit [RiemannSurface S] [Nonempty S] in
/-- **The matched generator determines its data**: the permutation, the crossing on the last
middle circle, and the vertices off the lower circle of that crossing. -/
theorem eq_of_matched_eq (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
        (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)))
    (hP : ∀ k, P k ∈ range (F.lower k) ∩ range (F.meridianSystem (τ k)))
    (hv : v ∈ range (F.lower (τ.symm (Fin.last t))) ∩
      range (F.middleSystem hε hε' (Fin.last t)))
    (hP' : ∀ k, P' k ∈ range (F.lower k) ∩ range (F.meridianSystem (τ' k)))
    (hv' : v' ∈ range (F.lower (τ'.symm (Fin.last t))) ∩
      range (F.middleSystem hε hε' (Fin.last t)))
    (he : SymmetricProductSpace.mk (update (Mu ∘ P) (τ.symm (Fin.last t)) v) =
      SymmetricProductSpace.mk (update (Mu ∘ P') (τ'.symm (Fin.last t)) v')) :
    τ = τ' ∧ v = v' ∧ ∀ k, k ≠ τ.symm (Fin.last t) → P k = P' k := by
  have hV := matched_mem (fun k i => (hMu k i).mapsTo) hP hv
  have hV' := matched_mem (fun k i => (hMu k i).mapsTo) hP' hv'
  have heq := congrFun (HS.eq_of_mk_eq_of_subordinate F.lower_disjoint
    (A := range ∘ F.lower) (fun k => (hV k).1) (fun k => (hV' k).1) he)
  obtain rfl : τ = τ' := Equiv.ext fun k => by
    by_contra hne
    exact disjoint_left.1 (F.disjoint_middleSystem hε
      (h.lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1)) h.le_radius hne) (hV k).2
      (heq k ▸ (hV' k).2)
  refine ⟨rfl, by simpa using heq (τ.symm (Fin.last t)), fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 fun e => hk (τ.eq_symm_apply.2 e)
  have hk' := heq k
  rw [update_of_ne hk, update_of_ne hk] at hk'
  exact (hMu k i).injOn (hi ▸ hP k) (hi ▸ hP' k) hk'

omit [RiemannSurface S] [Nonempty S] in
/-- **Every middle generator is matched**, once for each crossing of its last lower circle with
the meridian. -/
theorem existsUnique_matched (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
        (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)))
    {V : Fin (t + 1) → S} {σ : Equiv.Perm (Fin (t + 1))}
    (hV : ∀ k, V k ∈ range (F.lower k) ∩ range (F.middleSystem hε hε' (σ k))) {p : S}
    (hp : p ∈ range (F.lower (σ.symm (Fin.last t))) ∩ range (F.meridianSystem (Fin.last t))) :
    ∃! P : Fin (t + 1) → S, (∀ k, P k ∈ range (F.lower k) ∩ range (F.meridianSystem (σ k))) ∧
      P (σ.symm (Fin.last t)) = p ∧
      update (Mu ∘ P) (σ.symm (Fin.last t)) (V (σ.symm (Fin.last t))) = V := by
  set k₀ := σ.symm (Fin.last t) with hk₀
  have hpre : ∀ k, ∃ y ∈ range (F.lower k) ∩ range (F.meridianSystem (σ k)),
      (k = k₀ → y = p) ∧ (k ≠ k₀ → Mu y = V k) := fun k => by
    rcases eq_or_ne k k₀ with rfl | hk
    · exact ⟨p, by rwa [hk₀, σ.apply_symm_apply], fun _ => rfl, fun hne => absurd rfl hne⟩
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 fun e => hk (σ.eq_symm_apply.2 e)
      obtain ⟨y, hy, hyV⟩ := (hMu k i).surjOn (hi ▸ hV k)
      exact ⟨y, hi ▸ hy, fun e => absurd e hk, fun _ => hyV⟩
  choose P hP hP0 hPV using hpre
  have hfin : update (Mu ∘ P) k₀ (V k₀) = V := funext fun k => by
    rcases eq_or_ne k k₀ with rfl | hk
    · rw [update_self]
    · rw [update_of_ne hk, comp_apply, hPV k hk]
  refine ⟨P, ⟨hP, hP0 k₀ rfl, hfin⟩, fun P' ⟨hP', hp', he⟩ => funext fun k => ?_⟩
  have hv : V k₀ ∈ range (F.lower k₀) ∩ range (F.middleSystem hε hε' (Fin.last t)) := by
    simpa [hk₀] using hV k₀
  rcases eq_or_ne k k₀ with rfl | hk
  · exact hp'.trans (hP0 k₀ rfl).symm
  · exact (eq_of_matched_eq h hMu hP' hv hP hv (congrArg SymmetricProductSpace.mk
      (he.trans hfin.symm))).2.2 k hk

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
