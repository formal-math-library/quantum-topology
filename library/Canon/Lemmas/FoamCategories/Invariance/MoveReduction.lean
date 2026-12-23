/-
The invariance of the foam complex reduced to the single moves.
-/
import Canon.FoamCategories.FoamHomology
import Canon.Lemmas.FoamCategories.Invariance.DirectComplex
import Canon.Lemmas.FoamCategories.Invariance.PathComplex
import Mathlib.Algebra.Homology.Homotopy

/-!
# Invariance reduced to the single moves

* `FoamCat.exists_stage_fitsStage`: a stage from which on a sequence of layers fits.
* `FoamCat.IsTanglePath.even_length_iff`: layers keep the parity of the number of strands.
* `FoamCat.exists_stage_directComplex_homotopyEquiv`: if the single moves keep the complexes of
  their layers up to homotopy, framed isotopy keeps the complex without turned crossings at all
  large stages.
* `FoamCat.nonempty_foamHomology_iso`: homotopy equivalent complexes have the same homology.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered

namespace FoamCat

variable {n : ℕ}

/-- There is a stage from which on a sequence of layers fits. -/
theorem exists_stage_fitsStage : ∀ ls : List (LinkLayer n), ∃ s₀, ∀ s, s₀ ≤ s → FitsStage s ls
  | [] => ⟨0, fun _ _ _ h => absurd h (by simp)⟩
  | l :: ls => by
    obtain ⟨s₀, h₀⟩ := exists_stage_fitsStage ls
    refine ⟨max s₀ (max (l.dom Strand.reverse PEmpty.elim).length
      (l.cod Strand.reverse PEmpty.elim).length), fun s hs l' hl' => ?_⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · constructor <;> omega
    · exact h₀ s (by omega) l' hl'

/-- Layers keep the parity of the number of strands. -/
theorem IsTanglePath.even_length_iff : ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)},
    IsTanglePath u ls v → (Even u.length ↔ Even v.length)
  | [], _, _, h => by
    obtain rfl := h
    rfl
  | (p, g, q) :: _, _, _, h => by
    rw [h.1]
    refine Iff.trans ?_ (even_length_iff h.2)
    rcases g with f | x | x | ⟨x, y, over⟩
    · exact f.elim
    all_goals simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, Nat.even_add]

variable {k : Type u} [CommRing k]

/-- If every move of regular isotopy and every curl move keeps the complex of its layers up to
homotopy at the stages that fit them with one to spare, two framed isotopic diagrams have homotopy
equivalent complexes at all large stages. -/
theorem exists_stage_directComplex_homotopyEquiv
    (hmove : ∀ (M M' : List (LinkLayer n)) (p q : List (Strand n)),
      Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M' →
      ∀ (s : ℕ) (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
        (hΦ : IsFoamation n Φ) (w w' : List (Strand n))
        (h : IsTanglePath w (M.map (Layer.whisker p q)) w')
        (h' : IsTanglePath w (M'.map (Layer.whisker p q)) w'),
      Even w.length → FitsStage s (M.map (Layer.whisker p q)) →
      FitsStage s (M'.map (Layer.whisker p q)) →
      FitsStage (s - 1) (M.map (Layer.whisker p q)) →
      FitsStage (s - 1) (M'.map (Layer.whisker p q)) →
      Nonempty (HomotopyEquiv
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1))
    {D D' : LinkDiagram n} (hD : FramedIsotopic D D') :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
      (hΦ : IsFoamation n Φ),
      Nonempty (HomotopyEquiv (directComplex hΦ D.1 D.2).1 (directComplex hΦ D'.1 D'.2).1) := by
  induction hD with
  | refl D => exact ⟨0, fun _ _ _ _ => ⟨.refl _⟩⟩
  | symm D D' _ ih =>
    obtain ⟨s₀, h⟩ := ih
    exact ⟨s₀, fun s hs Φ hΦ => (h s hs Φ hΦ).map HomotopyEquiv.symm⟩
  | trans D D' D'' _ _ ih ih' =>
    obtain ⟨s₀, h⟩ := ih
    obtain ⟨s₁, h'⟩ := ih'
    refine ⟨max s₀ s₁, fun s hs Φ hΦ => ?_⟩
    obtain ⟨e⟩ := h s (by omega) Φ hΦ
    obtain ⟨e'⟩ := h' s (by omega) Φ hΦ
    exact ⟨e.trans e'⟩
  | rel D D' hstep =>
    obtain ⟨A, C, M, M', p, q, hmv, hls, hls'⟩ : ∃ (A C M M' : List (LinkLayer n))
        (p q : List (Strand n)),
        (Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M') ∧
        D.1 = A ++ M.map (Layer.whisker p q) ++ C ∧
        D'.1 = A ++ M'.map (Layer.whisker p q) ++ C := by
      rcases hstep with ⟨A, C, M, M', p, q, h, e⟩ | ⟨A, C, M, M', p, q, h, e⟩
      · exact ⟨A, C, M, M', p, q, .inl h, e⟩
      · exact ⟨A, C, M, M', p, q, .inr h, e⟩
    obtain ⟨s₀, hfit⟩ := exists_stage_fitsStage (D.1 ++ D'.1)
    refine ⟨s₀ + 1, fun s hs Φ hΦ => ?_⟩
    obtain ⟨ls, hp⟩ := D
    obtain ⟨ls', hp'⟩ := D'
    subst hls
    subst hls'
    refine nonempty_pathComplex_congr (fun u => completedObj Φ (stageWeight s u))
      (layerComplex Φ hΦ.additive hΦ.rickardBounded) hp hp' fun w w' hA hw hw' => ?_
    exact hmove M M' p q hmv s Φ hΦ w w' hw hw' ((IsTanglePath.even_length_iff hA).1 (by simp))
      (fun l hl => hfit s (by omega) l (by simp [hl]))
      (fun l hl => hfit s (by omega) l (by simp [hl]))
      (fun l hl => hfit (s - 1) (by omega) l (by simp [hl]))
      (fun l hl => hfit (s - 1) (by omega) l (by simp [hl]))

/-- Homotopy equivalent complexes of webs have the same homology of foams. -/
theorem nonempty_foamHomology_iso {a : NFoam k n}
    {K L : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ} (e : HomotopyEquiv K L) (i j : ℤ) :
    Nonempty (foamHomology K i j ≅ foamHomology L i j) :=
  letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  letI : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  ⟨((((linearCoyoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      (Opposite.op ((toBullet a a).obj (qIdentity a j)))).mapHomotopyEquiv
        ((toBullet a a).mapHomotopyEquiv e)).toHomologyIso i)⟩

end FoamCat

end
