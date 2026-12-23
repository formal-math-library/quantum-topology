import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainPins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLifts

/-!
# Pinned simplices from two opposite faces

If the vertices of a simplex are those of two disjoint faces, an arrow between the images of two
pinned simplices lifts with given pinned arrows on the two faces.

## Main results

* `HigherCat.Bridge.exists_arrow_lift_faces`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {a b : SimplexCategoryᵒᵖ}
  {a' a'' : SimplexCategoryᵒᵖ}

/-- The map taking two faces of the simplices of a level. -/
abbrev twoFacesApp (b : SimplexCategoryᵒᵖ) (θ : a'.unop ⟶ a.unop) (θ' : a''.unop ⟶ a.unop)
    (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (Y.obj a).obj b ⟶ (Y.obj a').obj b ⊗ (Y.obj a'').obj b :=
  CartesianMonoidalCategory.lift ((Y.map θ.op).app b) ((Y.map θ'.op).app b)

variable {θ : a'.unop ⟶ a.unop} {θ' : a''.unop ⟶ a.unop}

/-- If the vertices are those of two disjoint faces, a pinned simplex is a simplex with these two
faces pinned. -/
theorem isPullback_pinned_twoFaces (hθ : Function.Injective θ.toOrderHom)
    (hθ' : Function.Injective θ'.toOrderHom) (hd : ∀ v w, θ.toOrderHom v ≠ θ'.toOrderHom w)
    (hcov : ∀ w, (∃ v, θ.toOrderHom v = w) ∨ ∃ v, θ'.toOrderHom v = w) :
    IsPullback (twoFacesApp b θ θ' (pinned Y)) (((pinnedι Y).app a).app b)
      (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app a'').app b) (twoFacesApp b θ θ' Y) := by
  have w : twoFacesApp b θ θ' (pinned Y) ≫
      (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app a'').app b) =
      ((pinnedι Y).app a).app b ≫ twoFacesApp b θ θ' Y := by
    rw [lift_map, comp_lift]
    congr 1
    · exact congrArg (fun t => t.app b) ((pinnedι Y).naturality θ.op)
    · exact congrArg (fun t => t.app b) ((pinnedι Y).naturality θ'.op)
  have hsplit : ∀ (s : PullbackCone (((pinnedι Y).app a').app b ⊗ₘ
      ((pinnedι Y).app a'').app b) (twoFacesApp b θ θ' Y)),
      (s.fst ≫ fst _ _) ≫ ((pinnedι Y).app a').app b = s.snd ≫ (Y.map θ.op).app b ∧
        (s.fst ≫ snd _ _) ≫ ((pinnedι Y).app a'').app b = s.snd ≫ (Y.map θ'.op).app b := by
    intro s
    have h₁ := congrArg (· ≫ fst _ _) s.condition
    have h₂ := congrArg (· ≫ snd _ _) s.condition
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd] at h₁ h₂
    exact ⟨(Category.assoc _ _ _).trans h₁, (Category.assoc _ _ _).trans h₂⟩
  have hlift : ∀ s : PullbackCone (((pinnedι Y).app a').app b ⊗ₘ
      ((pinnedι Y).app a'').app b) (twoFacesApp b θ θ' Y),
      ∃ φ : s.pt ⟶ ((pinned Y).obj a).obj b, φ ≫ twoFacesApp b θ θ' (pinned Y) = s.fst ∧
        φ ≫ ((pinnedι Y).app a).app b = s.snd := by
    intro s
    obtain ⟨h₁, h₂⟩ := hsplit s
    classical
    let g : Fin (a.unop.len + 1) → (s.pt ⟶ ((pinned Y) _⦋0⦌).obj b) := fun u =>
      if h : ∃ v, θ.toOrderHom v = u then
        (s.fst ≫ fst _ _) ≫ vertexApp (pinned Y) a' b h.choose
      else (s.fst ≫ snd _ _) ≫ vertexApp (pinned Y) a'' b ((hcov u).resolve_left h).choose
    obtain ⟨φ, hφ, hφv⟩ := exists_pinned_lift s.snd g fun u => by
      by_cases h : ∃ v, θ.toOrderHom v = u
      · simp only [g, dif_pos h]
        rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, h₁, Category.assoc,
          face_vertexApp, h.choose_spec]
      · simp only [g, dif_neg h]
        rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, h₂, Category.assoc,
          face_vertexApp, ((hcov u).resolve_left h).choose_spec]
    refine ⟨φ, ?_, hφ⟩
    rw [comp_lift]
    ext : 1
    · rw [lift_fst]
      refine pinned_hom_ext ?_ fun u => ?_
      · rw [h₁, ← hφ, Category.assoc, Category.assoc]
        exact congrArg (φ ≫ ·) (congrArg (fun t => t.app b) ((pinnedι Y).naturality θ.op))
      · rw [Category.assoc, face_vertexApp, hφv]
        have h : ∃ v, θ.toOrderHom v = θ.toOrderHom u := ⟨u, rfl⟩
        simp only [g, dif_pos h]
        congr 1
        exact congrArg (vertexApp (pinned Y) a' b) (hθ h.choose_spec)
    · rw [lift_snd]
      refine pinned_hom_ext ?_ fun u => ?_
      · rw [h₂, ← hφ, Category.assoc, Category.assoc]
        exact congrArg (φ ≫ ·) (congrArg (fun t => t.app b) ((pinnedι Y).naturality θ'.op))
      · rw [Category.assoc, face_vertexApp, hφv]
        have h : ¬ ∃ v, θ.toOrderHom v = θ'.toOrderHom u := fun ⟨v, hv⟩ => hd v u hv
        simp only [g, dif_neg h]
        congr 1
        exact congrArg (vertexApp (pinned Y) a'' b)
          (hθ' ((hcov _).resolve_left h).choose_spec)
  choose φ hφ₁ hφ₂ using hlift
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ φ hφ₁ hφ₂ fun s m hm₁ hm₂ => ?_⟩⟩
  refine pinned_hom_ext (hm₂.trans (hφ₂ s).symm) fun u => ?_
  have e := hm₁.trans (hφ₁ s).symm
  rcases hcov u with ⟨u', rfl⟩ | ⟨u', rfl⟩
  · have := congrArg (· ≫ fst _ _ ≫ vertexApp (pinned Y) a' b u') e
    simpa [face_vertexApp] using this
  · have := congrArg (· ≫ snd _ _ ≫ vertexApp (pinned Y) a'' b u') e
    simpa [face_vertexApp] using this

/-- If the vertices are those of two disjoint faces, forgetting pins and taking the two faces form a
homotopy pullback at every level of the second direction. -/
theorem isHomotopyPullback_pinned_twoFaces (hrows : ∀ c, IsSegalSpace (Y.obj c))
    (hθ : Function.Injective θ.toOrderHom) (hθ' : Function.Injective θ'.toOrderHom)
    (hd : ∀ v w, θ.toOrderHom v ≠ θ'.toOrderHom w)
    (hcov : ∀ w, (∃ v, θ.toOrderHom v = w) ∨ ∃ v, θ'.toOrderHom v = w) :
    IsHomotopyPullback (((pinnedι Y).app a).app b) (twoFacesApp b θ θ' (pinned Y))
      (twoFacesApp b θ θ' Y) (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app a'').app b) := by
  have hD : SSet.KanComplex ((discreteSpace (levelPoint Y 0)).obj b) :=
    discrete_kanComplex (levelPoint Y 0)
  have hY : ∀ c, SSet.KanComplex ((Y.obj c).obj b) := fun c => (hrows c).kanComplex_obj b
  have hP : ∀ c, SSet.KanComplex (((pinned Y).obj c).obj b) := fun c =>
    (isSegalSpace_pinned_row hrows c).kanComplex_obj b
  have hF : ∀ c, Fibration (((pinnedι Y).app c).app b) := fun c => by
    have := kanComplex_vertexPower c ((discreteSpace (levelPoint Y 0)).obj b)
    have := hY (op ⦋0⦌)
    have := kanComplex_vertexPower c ((Y _⦋0⦌).obj b)
    exact @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app c).app b)
      (((markLeg Y).app c).app b) (kanComplex_vertexPower c _) this
  have := fibration_tensorHom (((pinnedι Y).app a').app b) (((pinnedι Y).app a'').app b)
  have := kanComplex_tensor ((Y.obj a').obj b) ((Y.obj a'').obj b)
  have := kanComplex_tensor (((pinned Y).obj a').obj b) (((pinned Y).obj a'').obj b)
  exact .of_isWeakEquivalence_lift (isPullback_pinned_twoFaces hθ hθ' hd hcov).w.symm
    (isWeakEquivalence_hoPullback_lift_of_isPullback (isPullback_pinned_twoFaces hθ hθ' hd hcov))

/-- If the vertices of a simplex are those of two disjoint faces, an arrow between the images of two
pinned simplices is the image of a pinned arrow with given pinned arrows on the two faces. -/
theorem exists_arrow_lift_faces (hrows : ∀ c, IsSegalSpace (Y.obj c)) {n m l : ℕ}
    {θ : ⦋m⦌ ⟶ ⦋n⦌} {θ' : ⦋l⦌ ⟶ ⦋n⦌} (hθ : Function.Injective θ.toOrderHom)
    (hθ' : Function.Injective θ'.toOrderHom) (hd : ∀ v w, θ.toOrderHom v ≠ θ'.toOrderHom w)
    (hcov : ∀ w, (∃ v, θ.toOrderHom v = w) ∨ ∃ v, θ'.toOrderHom v = w)
    {s t : levelPoint (pinned Y) n} (u : HoArrow (Y _⦋n⦌)) (hs : u.src = mapPoint (pinnedι Y) s)
    (ht : u.tgt = mapPoint (pinnedι Y) t) (f : HoArrow ((pinned Y) _⦋m⦌))
    (hfs : f.src = levelMap θ s) (hft : f.tgt = levelMap θ t)
    (hf : f.map ((pinnedι Y).app (op ⦋m⦌)) = u.map (Y.map θ.op)) (g : HoArrow ((pinned Y) _⦋l⦌))
    (hgs : g.src = levelMap θ' s) (hgt : g.tgt = levelMap θ' t)
    (hg : g.map ((pinnedι Y).app (op ⦋l⦌)) = u.map (Y.map θ'.op)) :
    ∃ w : HoArrow ((pinned Y) _⦋n⦌), w.src = s ∧ w.tgt = t ∧
      w.map ((pinnedι Y).app (op ⦋n⦌)) = u ∧ w.map ((pinned Y).map θ.op) = f ∧
        w.map ((pinned Y).map θ'.op) = g := by
  let F (W : SimplicialObject (SimplicialObject SSet.{u})) : W _⦋n⦌ ⟶ W _⦋m⦌ ⊗ W _⦋l⦌ :=
    lift (W.map θ.op) (W.map θ'.op)
  let I : (pinned Y) _⦋m⦌ ⊗ (pinned Y) _⦋l⦌ ⟶ Y _⦋m⦌ ⊗ Y _⦋l⦌ :=
    (pinnedι Y).app (op ⦋m⦌) ⊗ₘ (pinnedι Y).app (op ⦋l⦌)
  have sq (b : SimplexCategoryᵒᵖ) : IsHomotopyPullback (((pinnedι Y).app (op ⦋n⦌)).app b)
      ((F (pinned Y)).app b) ((F Y).app b) (I.app b) :=
    isHomotopyPullback_pinned_twoFaces (a := op ⦋n⦌) (a' := op ⦋m⦌) (a'' := op ⦋l⦌) (b := b)
      hrows hθ hθ' hd hcov
  obtain ⟨β, βs, βt, β₁, β₂⟩ := HoArrow.exists_map_fst_snd f g
    (x := ((F (pinned Y)).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (y := ((F (pinned Y)).app (op ⦋0⦌)).app (op ⦋0⦌) t) hfs.symm hgs.symm hft.symm hgt.symm
  have e : u.map (F Y) = β.map I := by
    refine HoArrow.eq_of_map_fst_snd ?_ ?_ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hs, βs]
      exact congrArg (fun k => (k.app (op ⦋0⦌)) s) (sq (op ⦋0⦌)).1
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, ht, βt]
      exact congrArg (fun k => (k.app (op ⦋0⦌)) t) (sq (op ⦋0⦌)).1
    · rw [HoArrow.map_map, HoArrow.map_map, lift_fst, tensorHom_fst, ← HoArrow.map_map, β₁, hf]
    · rw [HoArrow.map_map, HoArrow.map_map, lift_snd, tensorHom_snd, ← HoArrow.map_map, β₂, hg]
  have hP := isSegalSpace_pinned_row hrows
  obtain ⟨w, ws, wt, w₁, w₂⟩ := HoArrow.exists_lift_of_cover (hP _).kanComplex_obj
    (hrows _).kanComplex_obj
    (isSegalSpace_tensor (hP (op ⦋m⦌)) (hP (op ⦋l⦌))).kanComplex_obj
    (isSegalSpace_tensor (hrows (op ⦋m⦌)) (hrows (op ⦋l⦌))).kanComplex_obj
    sq s t u β hs ht βs βt e
  refine ⟨w, ws, wt, w₁, ?_, ?_⟩
  · rw [← β₁, ← w₂, HoArrow.map_map, lift_fst]
  · rw [← β₂, ← w₂, HoArrow.map_map, lift_snd]

end HigherCat.Bridge
