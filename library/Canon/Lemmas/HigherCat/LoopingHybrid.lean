import Canon.HigherCat.Hybrid
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HybridHom

/-!
# Arrows and loopings of hybrid Segal spaces

The arrows between two objects of an m-hybrid (n+1)-fold Segal space form an (m-1)-hybrid n-fold
Segal space (Remark 2.18 of Calaque and Scheimbauer): the discreteness of the first places and
the completeness of the later ones both pass to the levelwise homotopy fibres. Hence the
`k`-fold looping of an m-hybrid (n+k)-fold Segal space is (m-k)-hybrid.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- Remark 2.18 of Calaque and Scheimbauer: the arrows between two objects of an m-hybrid
(n+1)-fold Segal space form an (m-1)-hybrid n-fold Segal space. The places of the space of arrows
are the places of the Segal space after the first: discreteness passes to the levelwise
homotopy fibres, and so does completeness. -/
theorem IsHybrid.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ} (h : IsHybrid m X)
    (x y : X.Obj) : IsHybrid (m - 1) (X.homSpace x y) := by
  have hc : ∀ (j : Fin n), (j : ℕ) < m - 1 → ∀ a : SimplexCategory,
      SatisfiesSC (X.curry.obj (op a)) j := by
    intro j hj a k
    obtain ⟨S, α, hα⟩ :=
      h.2.2.2 j.succ (by simp only [Fin.val_succ]; omega) ((consAt n a).obj k)
    rw [NUpleSimplicialSpace.freeze_curry_obj]
    exact ⟨S, Functor.whiskerLeft (consAt n ⦋0⦌).op α, fun x => hα _⟩
  have hs : ∀ (i : Fin n), m - 1 ≤ (i : ℕ) → ∀ a : SimplexCategory,
      SatisfiesCSS (X.curry.obj (op a)) i :=
    fun i hi a => (h.2.2.1 i.succ (by simp only [Fin.val_succ]; omega)).curry_obj a
  exact ⟨h.1.homSpace x y, fun k => kanComplex_homSpace_obj (fun M => h.2.1 M.unop) x y (op k),
    fun i hi => SatisfiesCSS.hoPullbackFunctor _ _ (hs i hi ⦋1⦌)
      ((hs i hi ⦋0⦌).tensor (hs i hi ⦋0⦌)) (satisfiesCSS_const_point i),
    fun j hj => SatisfiesSC.hoPullbackFunctor _ _ (fun _ => h.2.1 _) (fun K => by
        have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := h.2.1 _
        exact kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)) (hc j hj ⦋1⦌)
      (SatisfiesSC.tensor (fun _ => h.2.1 _) (fun _ => h.2.1 _) (hc j hj ⦋0⦌) (hc j hj ⦋0⦌))⟩

/-- The `k`-fold looping of an m-hybrid (n+k)-fold Segal space is an (m-k)-hybrid n-fold Segal
space. -/
theorem IsHybrid.iteratedLooping :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)} {m : ℕ},
      IsHybrid m X → ∀ x : X.Obj, IsHybrid (m - k) (NUpleSimplicialSpace.iteratedLooping k X x)
  | 0, _, _, _, h, _ => h
  | k + 1, n, X, m, h, x => by
      have h' := IsHybrid.iteratedLooping k (m := m - 1)
        (IsHybrid.homSpace (n := n + k) h x x) (X.idHom x)
      have e : m - 1 - k = m - (k + 1) := by omega
      rw [e] at h'
      exact h'

end HigherCat
