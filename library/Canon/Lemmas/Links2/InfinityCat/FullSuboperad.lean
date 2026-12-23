import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Published2.InfinityCat.FullSuboperad

/-!
# Full suboperads are ∞-operads

The full suboperad of an ∞-operad spanned by a set of colours is an ∞-operad, and its inclusion
keeps the coCartesian edges over inert maps.

## Main results

* `Published2.isInfinityOperad_fullSuboperad`: a full suboperad is an ∞-operad.
* `Published2.isCoCartesianEdge_of_fullSuboperad`: its inclusion is a map of ∞-operads.
* `Published2.mem_fullSuboperad_iff_of_rho`: for a set of colours closed under equivalence, an
  object belongs to the full suboperad exactly when its colours belong to the set.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open SSet hiding fullSubcomplex

namespace Published2

variable {O : SSet.{u}} {p : O ⟶ NFin.{u}} {D : Set (Color p)}

/-- The objects of the full suboperad spanned by `D` are the sums of colours in `D`. -/
theorem vertex_mem_fullSuboperad_iff {x : O _⦋0⦌} :
    x ∈ (fullSuboperad p D).obj (op ⦋0⦌) ↔ ∃ n, p.app _ x = NFin.pt n ∧ ∀ i : Fin n, ∃ c ∈ D,
      ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ O.δ 0 e = c.1 ∧ p.app _ e = (NFin.rho n i).edge ∧
        IsCoCartesianEdge p e :=
  vertex_mem_fullSubcomplex_iff x

/-- An inert map that sends `i` to `j`, followed by `ρ^j`, is `ρ^i`. -/
theorem inert_comp_rho {m n : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of m} (hf : FinPtd.IsInert f)
    {i : Fin n} {j : Fin m} (h : f i = some j) : f ≫ FinPtd.rho m j = FinPtd.rho n i := by
  funext k
  change (f k).bind (FinPtd.rho m j) = if k = i then some (0 : Fin 1) else none
  split_ifs with hk
  · subst hk
    rw [h]
    exact if_pos rfl
  · rcases hfk : f k with _ | l
    · rfl
    · refine if_neg fun hl : l = j => hk ?_
      exact (hf j).unique (hl ▸ hfk) h

/-- The end of a coCartesian edge over an inert map belongs to a full suboperad if its start
does. -/
theorem mem_fullSuboperad_of_isCoCartesianEdge [Quasicategory O] {e : O _⦋1⦌}
    (he : IsCoCartesianEdge p e) (hi : NFin.IsInertEdge (p.app _ e))
    (hx : O.δ 1 e ∈ (fullSuboperad p D).obj (op ⦋0⦌)) :
    O.δ 0 e ∈ (fullSuboperad p D).obj (op ⦋0⦌) := by
  have hq : InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd) p
  obtain ⟨n, hn, hx⟩ := vertex_mem_fullSuboperad_iff.1 hx
  obtain ⟨⟨m⟩, hm⟩ := (nerveEquiv (C := FinPtd.{u})).symm.surjective (p.app _ (O.δ 0 e))
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (C := FinPtd.{u}) (x := FinPtd.of n) (y := FinPtd.of m)
    (Edge.mk (p.app _ e) ((δ_naturality_apply p 1 e).symm.trans hn)
      ((δ_naturality_apply p 0 e).symm.trans hm.symm))
  have hf : ComposableArrows.mk₁ f = p.app _ e := congrArg Edge.edge hf
  have hfi : FinPtd.IsInert f := by
    rw [← hf] at hi
    exact hi
  refine vertex_mem_fullSuboperad_iff.2 ⟨m, hm.symm, fun j => ?_⟩
  obtain ⟨i, hij, -⟩ := hfi j
  obtain ⟨c, hc, d, hd₁, hd₀, hpd, hd⟩ := hx i
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex d hd₁
    (ComposableArrows.mk₂ f (FinPtd.rho m j) : NFin.{u} _⦋2⦌) ((nerve.δ₂_mk₂_eq _ _).trans hf)
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg _ (inert_comp_rho hfi hij)).trans hpd.symm))
  refine ⟨c, hc, O.δ 0 σ, ?_, ?_, ?_, ?_⟩
  · rw [← hσ₂]
    exact (δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm
  · rw [← hd₀, ← hσ₁]
    exact (δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm
  · rw [δ_naturality_apply, hσ]
    exact nerve.δ₀_mk₂_eq _ _
  · exact IsCoCartesianEdge.of_triangle (D := FinPtd) hq σ (hσ₂.symm ▸ he) (hσ₁.symm ▸ hd)

/-- The colours at the ends of two coCartesian edges with one start over the same `ρ^i` are
equivalent. -/
theorem exists_isInvertibleEdge_of_rho [Quasicategory O] {c d : Color p} {n : ℕ} {i : Fin n}
    {e f : O _⦋1⦌} (h : O.δ 1 f = O.δ 1 e) (he₀ : O.δ 0 e = c.1) (hf₀ : O.δ 0 f = d.1)
    (hpe : p.app _ e = (NFin.rho n i).edge) (hpf : p.app _ f = (NFin.rho n i).edge)
    (he : IsCoCartesianEdge p e) (hf : IsCoCartesianEdge p f) :
    ∃ g : Edge (X := (underlying p : SSet.{u})) c d, IsInvertibleEdge g := by
  have hq : InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd) p
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex f h (NFin.{u}.σ 1 (NFin.rho n i).edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hpe.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hpf.symm)
  have hp₀ : p.app _ (O.δ 0 σ) = NFin.{u}.σ 0 (NFin.pt 1) := by
    rw [δ_naturality_apply, hσ]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [(NFin.rho n i).tgt_eq]
  have hc := IsCoCartesianEdge.of_triangle (D := FinPtd) hq σ (hσ₂.symm ▸ he) (hσ₁.symm ▸ hf)
  let g' : (underlying p : SSet.{u}) _⦋1⦌ :=
    ⟨O.δ 0 σ, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hp₀.symm⟩⟩
  let g : Edge (X := (underlying p : SSet.{u})) c d := Edge.mk g'
    (Subtype.ext ((δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
      σ).symm.trans ((congrArg (O.δ 0) hσ₂).trans he₀)))
    (Subtype.ext ((δ_comp_δ_self_apply (S := O) (i := (0 : Fin 2)) σ).trans
      ((congrArg (O.δ 0) hσ₁).trans hf₀)))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre g hc
  exact ⟨g, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Let `D` be closed under equivalence. An object with coCartesian edges over the `ρ^i` to colours
`c i` belongs to the full suboperad spanned by `D` exactly when the colours `c i` belong to `D`. -/
theorem mem_fullSuboperad_iff_of_rho [Quasicategory O]
    (hD : ∀ {c d : Color p} (g : Edge (X := (underlying p : SSet.{u})) c d), IsInvertibleEdge g →
      d ∈ D → c ∈ D) {n : ℕ} {x : O _⦋0⦌} (hx : p.app _ x = NFin.pt n) {c : Fin n → Color p}
    {e : Fin n → O _⦋1⦌} (he : ∀ i, O.δ 1 (e i) = x ∧ O.δ 0 (e i) = (c i).1 ∧
      p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i)) :
    x ∈ (fullSuboperad p D).obj (op ⦋0⦌) ↔ ∀ i, c i ∈ D := by
  refine vertex_mem_fullSuboperad_iff.trans ⟨fun ⟨m, hm, h⟩ i => ?_, fun h =>
    ⟨n, hx, fun i => ⟨c i, h i, e i, he i⟩⟩⟩
  obtain rfl : m = n := congrArg ULift.down ((nerveEquiv (C := FinPtd.{u})).symm.injective
    (hm.symm.trans hx) : FinPtd.of m = FinPtd.of n)
  obtain ⟨d, hd, f, hf₁, hf₀, hpf, hf⟩ := h i
  obtain ⟨h₁, h₀, hpe, hce⟩ := he i
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_rho (hf₁.trans h₁.symm) h₀ hf₀ hpe hpf hce hf
  exact hD g hg hd

/-- A map from a simplex to `O` lies in a full simplicial subset as soon as it does so on a
simplicial subset that contains all vertices. -/
theorem exists_lift_fullSubcomplex {P : Set (O _⦋0⦌)} {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : A.obj (op ⦋0⦌) = Set.univ) {ω₀ : (A : SSet.{u}) ⟶ (fullSubcomplex O P : SSet.{u})}
    {ω : Δ[n] ⟶ O} (h : A.ι ≫ ω = ω₀ ≫ (fullSubcomplex O P).ι) :
    ∃ ω' : Δ[n] ⟶ (fullSubcomplex O P : SSet.{u}), A.ι ≫ ω' = ω₀ ∧
      ω' ≫ (fullSubcomplex O P).ι = ω := by
  have hω : Subcomplex.range ω ≤ fullSubcomplex O P := range_le_fullSubcomplex _ fun y => by
    have hy : y ∈ A.obj (op ⦋0⦌) := hA ▸ Set.mem_univ y
    have h₁ : (ω₀.app (op ⦋0⦌) ⟨y, hy⟩).1 = ω.app (op ⦋0⦌) y :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) h).symm
    exact h₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 (ω₀.app (op ⦋0⦌) ⟨y, hy⟩).2
  refine ⟨Subcomplex.lift ω hω, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (fullSubcomplex O P).ι, Category.assoc, Subcomplex.lift_ι, h]

/-- Edges in a full simplicial subset that exhibit an object as a product relative to `q` do so
also relative to the restriction of `q`. -/
theorem isRelativeProduct_fullSubcomplex {S : SSet.{u}} {q : O ⟶ S} {P : Set (O _⦋0⦌)} {n : ℕ}
    {x : (fullSubcomplex O P : SSet.{u}) _⦋0⦌} {e : Fin n → (fullSubcomplex O P : SSet.{u}) _⦋1⦌}
    (h : IsRelativeProduct q x.1 fun i => (e i).1) :
    IsRelativeProduct ((fullSubcomplex O P).ι ≫ q) x e := by
  intro k ω₀ σ τ₀ τ hx he hω hτ₀ hτ hττ₀
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ := h k (ω₀ ≫ (fullSubcomplex O P).ι)
    (fun i => σ i ≫ (fullSubcomplex O P).ι) τ₀ τ (fun v hv => congrArg Subtype.val (hx v hv))
    (fun i => congrArg Subtype.val (he i))
    (fun i m s t hst => congrArg Subtype.val (hω i m s t hst)) hτ₀ hτ hττ₀
  obtain ⟨ω', hω', rfl⟩ := exists_lift_fullSubcomplex
    (boundary_obj_eq_univ 0 (k + 1) k.succ_pos) hω₁
  refine ⟨ω', hω', hω₂, fun i => ?_⟩
  obtain ⟨σ', hσ₁, hσ₂, hσ₃⟩ := hω₃ i
  obtain ⟨σ'', hσ'', rfl⟩ := exists_lift_fullSubcomplex (horn_obj_zero _ _) hσ₁
  refine ⟨σ'', hσ'', hσ₂, ?_⟩
  rw [← cancel_mono (fullSubcomplex O P).ι, Category.assoc, hσ₃]

/-- An edge of a full suboperad that is coCartesian there and lies over an inert map is coCartesian
in the whole ∞-operad. -/
theorem isCoCartesianEdge_of_fullSuboperad (hp : IsInfinityOperad p)
    {e : (fullSuboperad p D : SSet.{u}) _⦋1⦌} (hi : NFin.IsInertEdge (p.app _ e.1))
    (he : IsCoCartesianEdge ((fullSuboperad p D).ι ≫ p) e) : IsCoCartesianEdge p e.1 := by
  have := hp.1
  obtain ⟨e₀, h₁, h₂, h₃⟩ := hp.2.1 (O.δ 1 e.1) _ hi (δ_naturality_apply p 1 e.1).symm
  exact isCoCartesianEdge_app_ι_of_lift (D := FinPtd) he h₁ h₂ h₃
    ((vertex_mem_fullSubcomplex_iff _).1 (mem_fullSuboperad_of_isCoCartesianEdge h₃ (h₂.symm ▸ hi)
      (h₁.symm ▸ ((fullSuboperad p D : SSet.{u}).δ 1 e).2)))

/-- **The full suboperad spanned by a set of colours is an ∞-operad.** -/
theorem isInfinityOperad_fullSuboperad (hp : IsInfinityOperad p) (D : Set (Color p)) :
    IsInfinityOperad ((fullSuboperad p D).ι ≫ p) := by
  have := hp.1
  have hq : InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd) p
  have hmem {e : O _⦋1⦌} (h₁ : O.δ 1 e ∈ (fullSuboperad p D).obj (op ⦋0⦌))
      (h₀ : O.δ 0 e ∈ (fullSuboperad p D).obj (op ⦋0⦌)) : e ∈ (fullSuboperad p D).obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (Edge.mk' e) ((vertex_mem_fullSubcomplex_iff _).1 h₁)
      ((vertex_mem_fullSubcomplex_iff _).1 h₀)
  refine ⟨quasicategory_fullSubcomplex _, fun x g hg hx => ?_, fun n x e hx he => ?_,
    fun n c hc => ?_⟩
  · obtain ⟨e, h₁, h₂, h₃⟩ := hp.2.1 x.1 g hg hx
    have hs : O.δ 1 e ∈ (fullSuboperad p D).obj (op ⦋0⦌) := h₁.symm ▸ x.2
    exact ⟨⟨e, hmem hs (mem_fullSuboperad_of_isCoCartesianEdge h₃ (h₂.symm ▸ hg) hs)⟩,
      Subtype.ext h₁, h₂, isCoCartesianEdge_fullSubcomplex_ι_comp p _ _ h₃⟩
  · refine isRelativeProduct_fullSubcomplex (hp.2.2.1 n x.1 (fun i => (e i).1) hx fun i => ?_)
    obtain ⟨h₁, h₂, h₃⟩ := he i
    exact ⟨congrArg Subtype.val h₁, h₂, isCoCartesianEdge_of_fullSuboperad hp
      (h₂.symm ▸ NFin.isInertEdge_rho n i) h₃⟩
  · obtain ⟨x, e, hx, he⟩ := hp.2.2.2 n (fun i => (c i).1) hc
    have hxD : x ∈ (fullSuboperad p D).obj (op ⦋0⦌) := by
      refine vertex_mem_fullSuboperad_iff.2 ⟨n, hx, fun i => ?_⟩
      obtain ⟨h₁, h₀, h₂, h₃⟩ := he i
      obtain ⟨m, hm, hci⟩ := vertex_mem_fullSuboperad_iff.1 (c i).2
      obtain rfl : m = 1 := congrArg ULift.down ((nerveEquiv (C := FinPtd.{u})).symm.injective
        (hm.symm.trans (hc i)) : FinPtd.of m = FinPtd.of 1)
      obtain ⟨d, hd, f, hf₁, hf₀, hpf, hf⟩ := hci 0
      obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over p (e i) f (h₀.trans hf₁.symm)
        (ComposableArrows.mk₂ (FinPtd.rho n i) (FinPtd.rho 1 0) : NFin.{u} _⦋2⦌)
        ((nerve.δ₂_mk₂_eq _ _).trans h₂.symm) ((nerve.δ₀_mk₂_eq _ _).trans hpf.symm)
      refine ⟨d, hd, O.δ 1 σ, ?_, ?_, ?_, ?_⟩
      · rw [← h₁, ← hσ₂]
        exact (δ_comp_δ_apply (S := O) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).symm
      · rw [← hf₀, ← hσ₀]
        exact (δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ)
      · rw [δ_naturality_apply, hσ]
        exact (nerve.δ₁_mk₂_eq _ _).trans
          (congrArg _ (inert_comp_rho (NFin.isInertEdge_rho n i) (if_pos rfl)))
      · exact IsCoCartesianEdge.comp_triangle (D := FinPtd) hq σ (hσ₂.symm ▸ h₃) (hσ₀.symm ▸ hf)
    refine ⟨⟨x, hxD⟩, fun i => ⟨e i, hmem ((he i).1.symm ▸ hxD) ((he i).2.1.symm ▸ (c i).2)⟩, hx,
      fun i => ⟨Subtype.ext (he i).1, Subtype.ext (he i).2.1, (he i).2.2.1,
        isCoCartesianEdge_fullSubcomplex_ι_comp p _ _ (he i).2.2.2⟩⟩

end Published2
