import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite

/-!
# Maps into a relative product are families of maps into the factors

The relative products of the definition of an ∞-operad are given by a lifting property. Here it
is read in terms of simplices, and its two lowest dimensions say what the source asks of mapping
spaces on components: over a fixed edge `β` of the base, an edge into the product with prescribed
components exists, and two edges with the same components are homotopic over `β`.

## Main results

* `FoundationalLemmas.InfinityOperad.exists_filler`: the lifting property in terms of faces.
* `FoundationalLemmas.InfinityOperad.exists_edge_of_components`: existence.
* `FoundationalLemmas.InfinityOperad.exists_homotopy_of_components`: uniqueness up to homotopy.
* `FoundationalLemmas.InfinityOperad.exists_edge_of_projections`: two objects with projections to
  the same colours are joined by an edge over the identity that is compatible with them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

variable {O S : SSet.{u}} {p : O ⟶ S} {x : O _⦋0⦌} {n : ℕ} {e : Fin n → O _⦋1⦌} {k : ℕ}

/-- The edge of a horn at the last vertex between the two last vertices is the last edge of the
face opposite to the first vertex. -/
theorem horn_edge_last (H) :
    horn.edge.{u} (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
        (Fin.le_last _) H =
      (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).map
        (SimplexCategory.mkOfSucc (Fin.last k)).op
        (horn.face (Fin.last (k + 2)) 0 (Fin.last_pos.ne)) := by
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a
  · exact (Fin.ext (by simp) : (Fin.last (k + 1)).castSucc = (Fin.last k).castSucc.succ).trans
      (Fin.zero_succAbove _).symm
  · exact (Fin.ext (by simp) : Fin.last (k + 2) = (Fin.last k).succ.succ).trans
      (Fin.zero_succAbove _).symm

/-- Order maps with the same values give the same operation on simplices. -/
theorem map_op_congr {X : SSet.{u}} {a b : ℕ} {φ ψ : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ i : Fin (a + 1), φ.toOrderHom i = ψ.toOrderHom i) (z : X _⦋b⦌) :
    X.map φ.op z = X.map ψ.op z := by
  rw [SimplexCategory.Hom.ext φ ψ (OrderHom.ext _ _ (funext h))]

/-- An order map which is the identity on values gives the identity on simplices. -/
theorem map_op_eq_self {X : SSet.{u}} {a : ℕ} {φ : ⦋a⦌ ⟶ ⦋a⦌}
    (h : ∀ i : Fin (a + 1), φ.toOrderHom i = i) (z : X _⦋a⦌) : X.map φ.op z = z := by
  rw [show φ = 𝟙 _ from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))]
  simp

/-- The lifting property of a relative product in terms of faces: `b` are the faces of the
simplex to be found, `g i` those of the simplex over it with last edge `e i`. -/
theorem exists_filler (hP : IsRelativeProduct p x e) (ω₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ O)
    (b : Fin (k + 2) → O _⦋k⦌) (hω₀ : ∀ a, boundary.ι a ≫ ω₀ = SSet.yonedaEquiv.symm (b a))
    (hx : O.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op (b 0) = x)
    (g : Fin n → Fin (k + 3) → O _⦋k + 1⦌)
    (hg : ∀ i (a c : Fin (k + 2)), a ≤ c → a.castSucc ≠ Fin.last (k + 2) →
      c.succ ≠ Fin.last (k + 2) → O.δ a (g i c.succ) = O.δ c (g i a.castSucc))
    (he : ∀ i, O.map (SimplexCategory.mkOfSucc (Fin.last k)).op (g i 0) = e i)
    (hb : ∀ i (a : Fin (k + 2)), O.δ (Fin.last (k + 1)) (g i a.castSucc) = b a)
    (τ₀ : S _⦋k + 1⦌) (hτ₀ : ∀ a, S.δ a τ₀ = p.app _ (b a)) (τ : Fin n → S _⦋k + 2⦌)
    (hτ : ∀ i j, j ≠ Fin.last (k + 2) → S.δ j (τ i) = p.app _ (g i j))
    (hττ₀ : ∀ i, S.δ (Fin.last (k + 2)) (τ i) = τ₀) :
    ∃ w : O _⦋k + 1⦌, (∀ a, O.δ a w = b a) ∧ p.app _ w = τ₀ ∧
      ∀ i, ∃ T : O _⦋k + 2⦌, (∀ j, j ≠ Fin.last (k + 2) → O.δ j T = g i j) ∧
        O.δ (Fin.last (k + 2)) T = w ∧ p.app _ T = τ i := by
  choose σ hσ using fun i => exists_hornMap (Fin.last (k + 2)) (g i) (hg i)
  let r : (∂Δ[k + 1] : SSet.{u}) ⟶ (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) :=
    Subcomplex.lift (∂Δ[k + 1].ι ≫ stdSimplex.δ (Fin.last (k + 2))) (by
      rintro m _ ⟨s, rfl⟩
      obtain ⟨a, ha⟩ := not_forall.1 s.2
      refine (mem_horn_iff _ _).2 fun h => ?_
      obtain ⟨j, hj⟩ | hj := h.ge (Set.mem_univ a.castSucc)
      · exact ha ⟨j, Fin.succAbove_right_injective (p := Fin.last (k + 2))
          ((hj.trans (Fin.succAbove_last_apply a).symm))⟩
      · exact (Fin.castSucc_lt_last a).ne hj)
  have hr : ∀ i, r ≫ σ i = ω₀ := fun i => boundary.hom_ext fun a => by
    have hf : boundary.ι.{u} a ≫ r = stdSimplex.δ (Fin.last (k + 1)) ≫
        horn.ι (Fin.last (k + 2)) a.castSucc (Fin.castSucc_lt_last a).ne := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, horn.ι_ι]
      change boundary.ι a ≫ ∂Δ[k + 1].ι ≫ stdSimplex.δ _ = _
      rw [boundary.ι_ι_assoc, ← Fin.succ_last (k + 1)]
      exact stdSimplex.δ_comp_δ (Fin.le_last a)
    rw [← Category.assoc, hf, Category.assoc, hσ, stdSimplex.δ_comp_yonedaEquiv_symm, hb, hω₀]
  refine (hP k ω₀ σ (SSet.yonedaEquiv.symm τ₀)
    (fun i => SSet.yonedaEquiv.symm (τ i)) ?_ ?_ ?_ ?_ ?_ ?_).elim ?_
  rotate_left 6
  · rintro ω ⟨h₁, h₂, h₃⟩
    refine ⟨SSet.yonedaEquiv ω, fun a => ?_, ?_, fun i => ?_⟩
    · rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, h₁, hω₀, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
    · obtain ⟨σ', e₁, e₂, e₃⟩ := h₃ i
      refine ⟨SSet.yonedaEquiv σ', fun j hj => ?_, ?_, ?_⟩
      · rw [← yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (Fin.last (k + 2)) j hj, e₁, hσ,
          Equiv.apply_symm_apply]
      · rw [← yonedaEquiv_δ_comp, e₃]
      · rw [← SSet.yonedaEquiv_comp, e₂, Equiv.apply_symm_apply]
  · intro v hv
    have hv' : v = (boundary.ι.{u} 0).app _ (stdSimplex.obj₀Equiv.symm (Fin.last k)) :=
      Subtype.ext (hv.trans (by
        rw [← Fin.succ_last k]
        exact stdSimplex.ext _ _ fun _ => (Fin.zero_succAbove (Fin.last k)).symm))
    rw [hv', ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hω₀]
    exact hx
  · intro i
    rw [horn_edge_last, NatTrans.naturality_apply, ← horn.yonedaEquiv_ι,
      ← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply]
    exact he i
  · intro i m s t ht
    rw [show t = r.app m s from Subtype.ext ht, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, hr]
  · refine boundary.hom_ext fun a => ?_
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hτ₀, ← Category.assoc, hω₀]
    exact (yonedaEquiv_symm_comp _ _).symm
  · intro i
    refine horn.hom_ext' fun j hj => ?_
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hτ i j hj, ← Category.assoc, hσ]
    exact (yonedaEquiv_symm_comp _ _).symm
  · intro i
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hττ₀]

/-- An edge into a relative product with prescribed components exists over every edge of the
base. -/
theorem exists_edge_of_components (hP : IsRelativeProduct p x e) (he : ∀ i, O.δ 1 (e i) = x)
    {y : O _⦋0⦌} (β : S _⦋1⦌) (hβ₁ : S.δ 1 β = p.app _ y) (hβ₀ : S.δ 0 β = p.app _ x)
    (g : Fin n → O _⦋1⦌) (hg₁ : ∀ i, O.δ 1 (g i) = y)
    (hg₀ : ∀ i, O.δ 0 (g i) = O.δ 0 (e i)) (τ : Fin n → S _⦋2⦌) (hτ₂ : ∀ i, S.δ 2 (τ i) = β)
    (hτ₀ : ∀ i, S.δ 0 (τ i) = p.app _ (e i)) (hτ₁ : ∀ i, S.δ 1 (τ i) = p.app _ (g i)) :
    ∃ h : O _⦋1⦌, O.δ 1 h = y ∧ O.δ 0 h = x ∧ p.app _ h = β ∧ ∀ i, ∃ T : O _⦋2⦌,
      O.δ 2 T = h ∧ O.δ 0 T = e i ∧ O.δ 1 T = g i ∧ p.app _ T = τ i := by
  obtain ⟨ω₀, hω₀⟩ := boundary.exists_desc₁
    (fun a => SSet.yonedaEquiv.symm (![x, y] a : O _⦋0⦌))
  refine (exists_filler hP (k := 0) ω₀ ![x, y] hω₀ ?_
    (fun i => ![e i, g i, g i]) ?_ ?_ ?_ β ?_ τ ?_ hτ₂).elim ?_
  rotate_left 6
  · rintro h ⟨hb, hp, hT⟩
    refine ⟨h, hb 1, hb 0, hp, fun i => ?_⟩
    obtain ⟨T, h₁, h₂, h₃⟩ := hT i
    exact ⟨T, h₂, h₁ 0 (by decide), h₁ 1 (by decide), h₃⟩
  · exact map_op_eq_self (fun a => by fin_cases a; rfl) x
  · intro i a c hac ha hc
    fin_cases a <;> fin_cases c <;> first
      | exact absurd hac (by decide)
      | exact absurd rfl hc
      | exact hg₀ i
  · exact fun i => map_op_eq_self (fun a => by fin_cases a <;> rfl) (e i)
  · intro i a
    fin_cases a
    exacts [he i, hg₁ i]
  · intro a
    fin_cases a
    exacts [hβ₀, hβ₁]
  · intro i j hj
    fin_cases j
    exacts [hτ₀ i, hτ₁ i, absurd rfl hj]

/-- Two edges into a relative product with the same components are homotopic over the base. -/
theorem exists_homotopy_of_components (hP : IsRelativeProduct p x e) (he : ∀ i, O.δ 1 (e i) = x)
    (h h' : O _⦋1⦌) (hh : O.δ 0 h = x) (hh' : O.δ 0 h' = x) (hs : O.δ 1 h = O.δ 1 h')
    (hp : p.app _ h = p.app _ h') (t t' : Fin n → O _⦋2⦌)
    (ht₂ : ∀ i, O.δ 2 (t i) = h) (ht₀ : ∀ i, O.δ 0 (t i) = e i)
    (ht'₂ : ∀ i, O.δ 2 (t' i) = h') (ht'₀ : ∀ i, O.δ 0 (t' i) = e i)
    (ht₁ : ∀ i, O.δ 1 (t i) = O.δ 1 (t' i)) (hpt : ∀ i, p.app _ (t i) = p.app _ (t' i)) :
    ∃ W : O _⦋2⦌, O.δ 2 W = h ∧ O.δ 0 W = O.σ 0 x ∧ O.δ 1 W = h' ∧
      p.app _ W = S.σ 1 (p.app _ h) := by
  let b : Fin 3 → O _⦋1⦌ := ![O.σ 0 x, h', h]
  obtain ⟨ω₀, hω₀⟩ := boundary.exists_desc (n := 0) (fun a => SSet.yonedaEquiv.symm (b a)) (by
    intro a c hac
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm ?_
    fin_cases a <;> fin_cases c <;> first
      | exact absurd hac (by decide)
      | skip
    · exact (SSet.δ_comp_σ_self_apply (S := O) 0 x).trans hh'.symm
    · exact ((SSet.δ_comp_σ_succ_apply (S := O) 0 x)).trans hh.symm
    · exact hs.symm)
  refine (exists_filler hP (k := 1) ω₀ b hω₀ ?_
    (fun i => ![O.σ 0 (e i), t' i, t i, t i]) ?_ ?_ ?_ (S.σ 1 (p.app _ h)) ?_
    (fun i => S.σ 1 (p.app _ (t i))) ?_ ?_).elim ?_
  rotate_left 7
  · rintro W ⟨hW, hWp, -⟩
    exact ⟨W, hW 2, hW 0, hW 1, hWp⟩
  · refine Eq.trans (map_op_congr (fun a => ?_) _) (SSet.δ_comp_σ_self_apply (S := O) 0 x)
    fin_cases a
    rfl
  · intro i a c hac ha hc
    fin_cases a <;> fin_cases c <;> first
      | exact absurd hac (by decide)
      | exact absurd rfl hc
      | skip
    · exact (ht'₀ i).trans (SSet.δ_comp_σ_self_apply (S := O) 0 (e i)).symm
    · exact (ht₀ i).trans (SSet.δ_comp_σ_succ_apply (S := O) 0 (e i)).symm
    · exact ht₁ i
  · intro i
    refine Eq.trans (map_op_congr (fun a => ?_) _)
      (SSet.δ_comp_σ_self_apply (S := O) 0 (e i))
    fin_cases a <;> rfl
  · intro i a
    fin_cases a
    · exact (SSet.δ_comp_σ_of_gt_apply (S := O) (i := 1) (j := 0) (by decide) (e i)).trans
        (congrArg _ (he i))
    · exact ht'₂ i
    · exact ht₂ i
  · intro a
    fin_cases a
    · refine (SSet.δ_comp_σ_of_le_apply (S := S) (i := 0) (j := 0) le_rfl _).trans ?_
      rw [← SSet.δ_naturality_apply p, hh, ← SSet.σ_naturality_apply p]
      rfl
    · exact (SSet.δ_comp_σ_self_apply (S := S) 1 _).trans hp
    · exact SSet.δ_comp_σ_succ_apply (S := S) 1 _
  · intro i j hj
    fin_cases j
    · refine (SSet.δ_comp_σ_of_le_apply (S := S) (i := 0) (j := 0) le_rfl _).trans ?_
      rw [← SSet.δ_naturality_apply p, ht₀, ← SSet.σ_naturality_apply p]
      rfl
    · exact (SSet.δ_comp_σ_self_apply (S := S) 1 _).trans (hpt i)
    · exact SSet.δ_comp_σ_succ_apply (S := S) 1 _
    · exact absurd rfl hj
  · intro i
    refine (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 2) (j := 1) (by decide) _).trans ?_
    rw [← SSet.δ_naturality_apply p, ht₂]

/-- In an ∞-operad two objects over `{*, 1, …, n}` with projections to the same colours are
joined by an edge over the identity which is compatible with the projections, and any two such
edges with the same triangles in the base are homotopic. -/
theorem exists_edge_of_projections {O : SSet.{u}} {p : O ⟶ NFin.{u}} (hp : IsInfinityOperad p)
    {n : ℕ} {x y : O _⦋0⦌} (hx : p.app _ x = NFin.pt n) {e e' : Fin n → O _⦋1⦌}
    (he : ∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧
      IsCoCartesianEdge p (e i))
    (hy : p.app _ y = NFin.pt n)
    (he' : ∀ i, O.δ 1 (e' i) = y ∧ p.app _ (e' i) = (NFin.rho n i).edge)
    (hc : ∀ i, O.δ 0 (e' i) = O.δ 0 (e i)) :
    ∃ h : O _⦋1⦌, (O.δ 1 h = y ∧ O.δ 0 h = x ∧ p.app _ h = NFin.σ 0 (NFin.pt n) ∧
        ∀ i, ∃ T : O _⦋2⦌, O.δ 2 T = h ∧ O.δ 0 T = e i ∧ O.δ 1 T = e' i ∧
          p.app _ T = NFin.σ 0 (NFin.rho n i).edge) ∧
      ∀ h' : O _⦋1⦌, O.δ 1 h' = y → O.δ 0 h' = x → p.app _ h' = NFin.σ 0 (NFin.pt n) →
        (∀ i, ∃ T : O _⦋2⦌, O.δ 2 T = h' ∧ O.δ 0 T = e i ∧ O.δ 1 T = e' i ∧
          p.app _ T = NFin.σ 0 (NFin.rho n i).edge) →
        ∃ W : O _⦋2⦌, O.δ 2 W = h ∧ O.δ 0 W = O.σ 0 x ∧ O.δ 1 W = h' ∧
          p.app _ W = NFin.σ 1 (p.app _ h) := by
  have hP := hp.2.2.1 n x e hx he
  obtain ⟨h, h₁, h₀, hh, hT⟩ := exists_edge_of_components hP (fun i => (he i).1)
    (NFin.σ 0 (NFin.pt n)) ((SSet.δ_comp_σ_succ_apply (S := NFin) 0 _).trans hy.symm)
    ((SSet.δ_comp_σ_self_apply (S := NFin) 0 _).trans hx.symm) e' (fun i => (he' i).1) hc
    (fun i => NFin.σ 0 (NFin.rho n i).edge)
    (fun i => (SSet.δ_comp_σ_of_gt_apply (S := NFin) (i := 1) (j := 0) (by decide) _).trans
      (congrArg _ (NFin.rho n i).src_eq))
    (fun i => (SSet.δ_comp_σ_self_apply (S := NFin) 0 _).trans (he i).2.1.symm)
    (fun i => (SSet.δ_comp_σ_succ_apply (S := NFin) 0 _).trans (he' i).2.symm)
  refine ⟨h, ⟨h₁, h₀, hh, hT⟩, fun h' h₁' h₀' hh' hT' => ?_⟩
  choose T hT₂ hT₀ hT₁ hTp using hT
  choose T' hT₂' hT₀' hT₁' hTp' using hT'
  exact exists_homotopy_of_components hP (fun i => (he i).1) h h' h₀ h₀' (h₁.trans h₁'.symm)
    (hh.trans hh'.symm) T T' hT₂ hT₀ hT₂' hT₀' (fun i => (hT₁ i).trans (hT₁' i).symm)
    (fun i => (hTp i).trans (hTp' i).symm)

end FoundationalLemmas.InfinityOperad
