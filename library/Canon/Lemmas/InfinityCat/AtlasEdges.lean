import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StrictTriangles

/-!
# Edges of the image of an atlas lift with a given end

Let `p : E ⟶ W` be a left fibration over `q : W ⟶ S` with `E` trivial over `S`.  An edge of `W`
whose source is in the image lifts to `E` with any given end over its end, as soon as the points
of `E ×_W E` over its end are ends of edges over its image in `S`.  So it does when the
self-intersection of the atlas is corepresented by an object with no obstruction along that edge.

## Main results

* `SSet.exists_lift_faces_of_rlp`: faces of a trivial fibration extend.
* `SSet.leftFibrations.exists_edge_to_of_backLift`: the lifting.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

variable {E W S : SSet.{u}}

/-- A trivial fibration lifts simplices from compatible lifts of all faces but one. -/
theorem exists_lift_faces_of_rlp {q : E ⟶ S}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) {n : ℕ} (i : Fin (n + 2))
    (f : ∀ j : Fin (n + 2), j ≠ i → E _⦋n⦌) (σ : S _⦋n + 1⦌)
    (hc : horn.IsCompatible fun j hj => yonedaEquiv.symm (f j hj))
    (hf : ∀ j hj, q.app _ (f j hj) = S.δ j σ) :
    ∃ τ : E _⦋n + 1⦌, q.app _ τ = σ ∧ ∀ j hj, E.δ j τ = f j hj := by
  have := hq Λ[n + 1, i].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq hc.desc Λ[n + 1, i].ι q (yonedaEquiv.symm σ) := ⟨horn.hom_ext' fun j hj => by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, yonedaEquiv_symm_comp, hf,
      stdSimplex.δ_comp_yonedaEquiv_symm]⟩
  refine ⟨yonedaEquiv sq.lift, ?_, fun j hj => ?_⟩
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i j hj, Category.assoc, sq.fac_left,
      horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]

variable {p : E ⟶ W} {q : W ⟶ S}

/-- **An edge with source in the image of an atlas lifts with any given end.** -/
theorem leftFibrations.exists_edge_to_of_backLift [Quasicategory S] (hq : leftFibrations q)
    (hp : leftFibrations p) (hE : (MorphismProperty.monomorphisms SSet.{u}).rlp (p ≫ q))
    (b : W _⦋1⦌) (hb : W.δ 1 b ∈ Set.range (p.app _)) (e : E _⦋0⦌) (he : p.app _ e = W.δ 0 b)
    (hback : ∀ r : (pullback p p) _⦋0⦌,
      (pullback.snd p p ≫ p ≫ q).app _ r = q.app _ (W.δ 0 b) →
        ∃ d : (pullback p p) _⦋1⦌, (pullback p p).δ 0 d = r ∧
          (pullback.snd p p ≫ p ≫ q).app _ d = q.app _ b) :
    ∃ d : E _⦋1⦌, E.δ 0 d = e ∧ p.app _ d = b := by
  obtain ⟨e₁, he₁⟩ := hb
  obtain ⟨β, hβ₁, hβ⟩ := hp.exists_lift_edge e₁ b he₁.symm
  -- the two lifts of the end as a point of the self-intersection
  let r₁ : (Δ[0] : SSet.{u}) ⟶ pullback p p :=
    pullback.lift (yonedaEquiv.symm (E.δ 0 β)) (yonedaEquiv.symm e) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, hβ, he])
  have hr₁ : (pullback.fst p p).app _ (yonedaEquiv r₁) = E.δ 0 β := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hr₂ : (pullback.snd p p).app _ (yonedaEquiv r₁) = e := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨d, hd₀, hd⟩ := hback (yonedaEquiv r₁) (by
    show q.app _ (p.app _ ((pullback.snd p p).app _ _)) = _
    rw [hr₂, he])
  let εu := (pullback.fst p p).app _ d
  let εv := (pullback.snd p p).app _ d
  have hεu₀ : E.δ 0 εu = E.δ 0 β := by rw [← δ_naturality_apply, hd₀, hr₁]
  have hεv₀ : E.δ 0 εv = e := by rw [← δ_naturality_apply, hd₀, hr₂]
  have hpε : p.app _ εu = p.app _ εv :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p) (g := p)) _) d
  have hεv : q.app _ (p.app _ εv) = q.app _ b := hd
  let γ := q.app _ b
  -- a triangle of the atlas over the degenerate one
  obtain ⟨τ, hτ, hτf⟩ := exists_lift_faces_of_rlp (E := E) hE (n := 1) (2 : Fin 3)
    (fun j _ => if j = 0 then εu else β) (S.σ 0 γ)
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
      exact hεu₀)
    (fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      · show q.app _ (p.app _ εu) = _
        rw [hpε, hεv]
        exact (δ_comp_σ_self_apply (i := (0 : Fin 2)) γ).symm
      · show q.app _ (p.app _ β) = _
        rw [hβ]
        exact (δ_comp_σ_succ_apply (i := (0 : Fin 2)) γ).symm)
  have hτ₀ : E.δ 0 τ = εu := hτf 0 (by decide)
  have hτ₁ : E.δ 1 τ = β := hτf 1 (by decide)
  let f := p.app _ (E.δ 2 τ)
  have hqf : q.app _ f = S.σ 0 (S.δ 1 γ) := by
    show q.app _ (p.app _ (E.δ 2 τ)) = _
    refine Eq.trans (b := (p ≫ q).app _ (E.δ 2 τ)) rfl ?_
    rw [δ_naturality_apply, hτ]
    exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) γ
  have hinv : W.IsInvertibleEdge f := hq.isInvertibleEdge_of_map (by
    rw [hqf]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  have hf₀ : W.δ 0 f = p.app _ (E.δ 1 εv) := by
    refine (δ_naturality_apply p 0 _).symm.trans ?_
    refine Eq.trans ?_ ((δ_naturality_apply p 1 εu).trans
      ((congrArg (W.δ 1) hpε).trans (δ_naturality_apply p 1 εv).symm))
    rw [← hτ₀]
    exact congrArg (p.app _) (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ)
  obtain ⟨f', hf'₀, hf'⟩ := hp.exists_edge_to_of_invertible (E.δ 1 εv) f hf₀ hinv
  obtain ⟨τ', hτ', hτ'f⟩ := hp.exists_lift_faces (n := 1) (1 : Fin 3) (by decide)
    (fun j _ => if j = 0 then εv else f') (p.app _ τ)
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      exact hf'₀.symm)
    (fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
      · show p.app _ εv = _
        rw [← δ_naturality_apply, hτ₀, hpε]
      · show p.app _ f' = _
        rw [← δ_naturality_apply, hf'])
  refine ⟨E.δ 1 τ', ?_, ?_⟩
  · refine ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ').trans
      (congrArg (E.δ 0) (hτ'f 0 (by decide)))).trans ?_
    exact hεv₀
  · rw [δ_naturality_apply, hτ', ← δ_naturality_apply, hτ₁, hβ]

end SSet

end
