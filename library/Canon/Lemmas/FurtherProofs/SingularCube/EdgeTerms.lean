/-
Spaces of perturbations which contain the perturbations of the cobordisms along the edges of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyPerturbation
import Canon.Lemmas.FurtherProofs.SingularCube.PairChoices
import Canon.Lemmas.FurtherProofs.SingularCube.VertexTerms

/-!
# The perturbations of the edges

The cobordisms along the edges of a cube of resolutions have perturbations in the collars of their
ends.  There are spaces of perturbations for the vertices which contain all of these.  So the
perturbations over the families of metrics can be those of the cobordisms along the edges.

## Main results

* `SingularInstanton.IsTame.exists_isVariation`: tame functions have derivatives.
* `FurtherProofs.SingularCube.exists_edgeTerms`: the perturbations of the edges.
-/

open SingularInstanton FurtherProofs.Orbifold
open scoped Quaternion

/-- A tame function and a function with the same values have the same derivative. -/
theorem SingularInstanton.IsTame.exists_isVariation {V : Set ℍ[ℝ]} {G : Gram} {A₀ B : Form}
    {f f' : Form → ℝ} (h : IsTame V G A₀ f) (hf : ∀ B ∈ configurationSpace V G A₀, f' B = f B)
    (hB : B ∈ configurationSpace V G A₀) : ∃ ν, IsVariation V f B ν ∧ IsVariation V f' B ν := by
  obtain ⟨n, Γ, rfl, hG, hA⟩ := h.1
  obtain ⟨ζ, T, E, R, hζ, hs⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, -, h1⟩ := hs.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) h
  exact ⟨_, hs.isVariation h1 hB, hs.isVariation (fun B hB => (h1 B hB).trans (hf B hB).symm) hB⟩

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

/-- **The perturbations of the edges** are those of the cobordisms. -/
theorem exists_edgeTerms {K : (P.Crossing → Fin 2) → FloerSlice}
    (S : ∀ s, VertexSlice X (K s) s) :
    ∃ (V : ∀ s, TermSpace (K s).datum) (F : (P.Crossing → Fin 2) → ℕ → Form → ℝ)
      (C : (P.Crossing → Fin 2) → ℕ → ℝ)
      (x y : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → SumSpace),
      (∀ s, (S s).HasTerms (V s) (F s) (C s)) ∧
      ∀ (v u) (h : u < v), (differing v u).card = 1 → ∀ (T R : ℝ) d',
        d' v u = edgeTerm (x v u) (y v u) → (∀ s r, r < s → (d' s r).IsFor R s r) →
          ∀ τ t, ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement)
            (fun s => (X.aux s).metric) X.model v u τ t,
              staticPerturbation (fun s => (X.ball s).arcLink.complement)
                (fun s => (X.aux s).metric) v u (familyFunction T (fun s => (X.aux s).perturbation)
                  F C (collarTerm d') v u) τ t B =
                    (X.cobordism v u h.le).perturbation (t - ∑ i ∈ differing v u, τ i) B := by
  classical
  -- the perturbations of the cobordisms at the vertex `s`
  let f (s w : P.Crossing → Fin 2) : Form → ℝ :=
    if h : w < s then (X.cobordism s w h.le).secondary₁ else
      if h : s < w then (X.cobordism w s h.le).secondary₀ else (X.aux s).perturbation
  have hf (s w) : IsTame (X.ball s).arcLink.complement (X.aux s).metric (X.model s) (f s w) := by
    simp only [f]
    split_ifs with h1 h2
    exacts [(X.cobordism_isTame s w h1.le).1, (X.cobordism_isTame w s h2.le).2, X.isTame s]
  choose V F C x hV hx using fun s => (S s).exists_hasTerms (hf s)
  refine ⟨V, F, C, x, fun v u => x u v, hV, fun v u h hc T R d' hd hd' τ t B hB => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
  have key (s : P.Crossing → Fin 2) (a : ℝ) (z : SumSpace) (B : Form) :
      ∑' k, ((1 : ℝ) • a • z : SumSpace) k / C s k * F s k B =
        a * ∑' k, z k / C s k * F s k B := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [one_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : f v u = (X.cobordism v u h.le).secondary₁ := dif_pos h
  have h2 : f u v = (X.cobordism v u h.le).secondary₀ := (dif_neg h.asymm).trans (dif_pos h)
  refine staticPerturbation_eq_endPerturbation (U := fun s => (X.ball s).arcLink.singularSetᶜ)
    (M := X.model) (f₁' := fun B => ∑' k, x v u k / C v k * F v k B)
    (f₂' := fun B => ∑' k, x u v k / C u k * F u k B) (isCollarTerm_collarTerm hd') h.le hi
    (fun s => (X.ball s).arcLink.isClosed_singularSet.isOpen_compl)
    (fun s => (X.ball s).arcLink.complement_eq_inter) (fun t B => ?_) (fun t B => ?_)
    (fun s B hB => ((X.isTame s).exists_isVariation (fun _ _ => rfl) hB).imp fun _ => And.left)
    (fun B hB => (h1 ▸ hf v u).exists_isVariation (fun B hB => h1 ▸ hx v u B hB) hB)
    (fun B hB => (h2 ▸ hf u v).exists_isVariation (fun B hB => h2 ▸ hx u v B hB) hB) hB
  · rw [collarTerm, pairPath_of_lt h, hd, hi, lastTime_singleton, Pi.neg_apply, neg_neg]
    exact key v _ _ B
  · rw [collarTerm, pairPath_of_gt h, hd, hi, lastTime_singleton]
    exact key u _ _ B

end FurtherProofs.SingularCube
