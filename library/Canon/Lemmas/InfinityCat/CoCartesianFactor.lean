import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# CoCartesian edges in the homotopy category

For a map `p : X ⟶ N(D)` with `X` a quasicategory, an edge of `X` has an arrow of `D` below it, and
a coCartesian edge `e : a ⟶ b` has its universal property in the homotopy category of `X`: every
morphism out of `a` over a factorisation through the arrow below `e` factors through `e`, in one
way only over a given arrow.  So in a square with two coCartesian sides over the same arrow and an
invertible side over an identity, the fourth side, over an identity, is invertible.

## Main results

* `InfinityCat.IsCoCartesianEdge.eq_of_comp_eq`: uniqueness of factorisations.
* `InfinityCat.IsCoCartesianEdge.exists_comp_eq`: existence of factorisations.
* `InfinityCat.IsCoCartesianEdge.isInvertibleEdge_of_square`: the square lemma.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} (p : X ⟶ nerve D)

/-- The arrow of `D` below an edge of `X`. -/
noncomputable def arrowBelow {a b : X _⦋0⦌} (e : Edge a b) :
    nerveEquiv (p.app _ a) ⟶ nerveEquiv (p.app _ b) :=
  nerve.homEquiv (e.map p)

variable {p}

/-- The arrows below the sides of a `2`-simplex compose. -/
theorem arrowBelow_comp {a b c : X _⦋0⦌} {e : Edge a b} {r : Edge b c} {f : Edge a c}
    (s : Edge.CompStruct e r f) : arrowBelow p e ≫ arrowBelow p r = arrowBelow p f :=
  nerve.homEquiv_comp (s.map p)

/-- The arrow below a degenerate edge is an identity. -/
theorem arrowBelow_id (a : X _⦋0⦌) : arrowBelow p (Edge.id a) = 𝟙 _ := by
  exact (congrArg nerve.homEquiv (Edge.map_id a p)).trans (nerve.homEquiv_id _)

/-- An edge whose image is degenerate has equal images of its ends, and lies over an identity. -/
theorem arrowBelow_eq_eqToHom {a b : X _⦋0⦌} {e : Edge a b} {s : (nerve D) _⦋0⦌}
    (h : p.app _ e.edge = (nerve D).σ 0 s) : ∃ hb : p.app _ b = p.app _ a,
      arrowBelow p e = eqToHom (congrArg nerveEquiv hb.symm) := by
  have ha : p.app _ a = s := by
    rw [← e.src_eq, δ_naturality_apply, h]
    exact δ_comp_σ_succ_apply (0 : Fin 1) s
  have hb : p.app _ b = s := by
    rw [← e.tgt_eq, δ_naturality_apply, h]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl s
  refine ⟨hb.trans ha.symm, ?_⟩
  have key : ∀ {x y : (nerve D) _⦋0⦌} (f : Edge x y) (hx : x = s) (hy : y = s),
      f.edge = (nerve D).σ 0 s →
        nerve.homEquiv f = eqToHom (congrArg nerveEquiv (hx.trans hy.symm)) := by
    rintro x y f rfl rfl hf
    rw [show f = Edge.id _ from Edge.ext hf]
    exact nerve.homEquiv_id _
  exact key (e.map p) ha hb h

/-- Parallel edges over the same arrow of `D` lie over the same edge of the nerve. -/
theorem app_edge_eq_of_arrowBelow_eq {a b : X _⦋0⦌} {e f : Edge a b}
    (h : arrowBelow p e = arrowBelow p f) : p.app _ e.edge = p.app _ f.edge :=
  congrArg Edge.edge (nerve.homEquiv.injective h)

/-- Two `2`-simplices of a nerve with the same faces opposite to the vertices `2` and `0` are
equal. -/
theorem nerve_ext_two {x y : (nerve D) _⦋2⦌} (h₂ : (nerve D).δ 2 x = (nerve D).δ 2 y)
    (h₀ : (nerve D).δ 0 x = (nerve D).δ 0 y) : x = y := by
  exact ComposableArrows.ext₂_of_arrow
    (ComposableArrows.arrowEquiv.symm.injective
      ((nerve.δ₂_two (C := D) x).symm.trans (h₂.trans (nerve.δ₂_two (C := D) y))))
    (ComposableArrows.arrowEquiv.symm.injective
      ((nerve.δ₂_zero (C := D) x).symm.trans (h₀.trans (nerve.δ₂_zero (C := D) y))))

variable [Quasicategory X]

/-- A factorisation through a coCartesian edge over a given arrow is unique in the homotopy
category. -/
theorem IsCoCartesianEdge.eq_of_comp_eq {a b c : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) {r r' : Edge b c} (hp : arrowBelow p r = arrowBelow p r')
    (h : Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk r'.toTruncated) :
    Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk r'.toTruncated := by
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk r.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e r f).2 hf.symm
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff e r' f).2 (h.symm.trans hf.symm)
  have hs : p.app _ s'.simplex = p.app _ s.simplex := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₂, s'.d₂]
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₀, s'.d₀]
      exact (app_edge_eq_of_arrowBelow_eq hp).symm
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := he.exists_three_simplex (X.σ 1 f.edge) s'.simplex s.simplex
    s.d₂ (s'.d₂.trans s.d₂.symm) ((δ_comp_σ_succ_apply 1 _).trans s.d₁.symm)
    ((δ_comp_σ_self_apply 1 _).trans s'.d₁.symm)
    ((nerve D).σ 2 (p.app _ s.simplex))
    ((δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans
      ((congrArg ((nerve D).σ 1) ((δ_naturality_apply p 1 _).symm.trans
        (congrArg (p.app _) s.d₁))).trans (σ_naturality_apply p 1 _).symm))
    ((δ_comp_σ_self_apply 2 _).trans hs.symm)
    (δ_comp_σ_succ_apply 2 _)
  have c : Edge.CompStruct r (Edge.id c) r' := Edge.CompStruct.mk (X.δ 0 ρ)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₃).trans s.d₀))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl ρ).symm.trans
      ((congrArg (X.δ 0) hρ₁).trans ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl
        _).trans (congrArg (X.σ 0) f.tgt_eq))))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₂).trans s'.d₀))
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans hc)

omit [Quasicategory X] in
/-- A morphism out of the source of a coCartesian edge factors through it over any factorisation
of the arrow below it. -/
theorem IsCoCartesianEdge.exists_comp_eq {a b c : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) (f : Edge a c)
    (φ : nerveEquiv (p.app _ b) ⟶ nerveEquiv (p.app _ c))
    (h : arrowBelow p e ≫ φ = arrowBelow p f) :
    ∃ r : Edge b c, arrowBelow p r = φ ∧ Nonempty (Edge.CompStruct e r f) := by
  have hmk : ∀ {x y : X _⦋0⦌} (g : Edge x y),
      ComposableArrows.mk₁ (arrowBelow p g) = p.app _ g.edge := fun g =>
    congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (g.map p))
  let t : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ (arrowBelow p e) φ
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex f.edge (f.src_eq.trans e.src_eq.symm) t
    ((nerve.δ₂_mk₂_eq _ _).trans (hmk e))
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁ h).trans (hmk f)))
  let r : Edge b c := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
      ((congrArg (X.δ 0) h₁).trans f.tgt_eq))
  refine ⟨r, ?_, ⟨Edge.CompStruct.mk σ h₂ rfl h₁⟩⟩
  have hr : r.map p = nerve.homEquiv.symm φ :=
    Edge.ext (((δ_naturality_apply p 0 σ).trans (congrArg _ hσ)).trans (nerve.δ₀_mk₂_eq _ _))
  rw [arrowBelow, hr, Equiv.apply_symm_apply]

/-- In a square with two coCartesian sides whose other two sides lie over identities, if the side
between the sources is invertible then so is the side between the targets. -/
theorem IsCoCartesianEdge.isInvertibleEdge_of_square {a b a' b' : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) {e' : Edge a' b'} (he' : IsCoCartesianEdge p e'.edge)
    {l : Edge a a'} {r : Edge b b'} (ha : p.app _ a' = p.app _ a) (hb : p.app _ b' = p.app _ b)
    (hl : arrowBelow p l = eqToHom (congrArg nerveEquiv ha.symm))
    (hr : arrowBelow p r = eqToHom (congrArg nerveEquiv hb.symm))
    (hsq : Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk l.toTruncated ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated)
    (hli : X.IsInvertibleEdge l.edge) : X.IsInvertibleEdge r.edge := by
  have := (isInvertibleEdge_iff_isIso_homMk l).1 hli
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (inv (Truncated.HomotopyCategory.homMk l.toTruncated))
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk k.toTruncated ≫
    Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk e.toTruncated ≫
    Truncated.HomotopyCategory.homMk r.toTruncated)
  obtain ⟨sf⟩ := (TwoCells.nonempty_compStruct_iff k e f).2 hf.symm
  obtain ⟨sl⟩ := (TwoCells.nonempty_compStruct_iff l k (Edge.id a)).2
    (by rw [hk, IsIso.hom_inv_id]; exact (Truncated.HomotopyCategory.homMk_id _).symm)
  obtain ⟨sr⟩ := (TwoCells.nonempty_compStruct_iff e r d).2 hd.symm
  obtain ⟨sl'⟩ := (TwoCells.nonempty_compStruct_iff l e' d).2 (hd.trans hsq).symm
  have hk' : arrowBelow p k = eqToHom (congrArg nerveEquiv ha) := by
    have := arrowBelow_comp (p := p) sl
    rw [hl, arrowBelow_id] at this
    rw [← cancel_epi (eqToHom (congrArg nerveEquiv ha.symm)), this, eqToHom_trans, eqToHom_refl]
  have hee' : arrowBelow p e ≫ eqToHom (congrArg nerveEquiv hb.symm) =
      eqToHom (congrArg nerveEquiv ha.symm) ≫ arrowBelow p e' := by
    rw [← hr, ← hl, arrowBelow_comp sr, arrowBelow_comp sl']
  have hf' : arrowBelow p e' ≫ eqToHom (congrArg nerveEquiv hb) = arrowBelow p f := by
    rw [← arrowBelow_comp sf, hk',
      ← cancel_epi (eqToHom (congrArg nerveEquiv ha.symm)), ← reassoc_of% hee']
    simp
  obtain ⟨r', hr', ⟨sr'⟩⟩ := he'.exists_comp_eq f _ hf'
  have e₁ := (TwoCells.nonempty_compStruct_iff e' r' f).1 ⟨sr'⟩
  rw [hf] at e₁
  have h₁ : Truncated.HomotopyCategory.homMk r.toTruncated ≫
      Truncated.HomotopyCategory.homMk r'.toTruncated = 𝟙 _ := by
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk r.toTruncated ≫
      Truncated.HomotopyCategory.homMk r'.toTruncated)
    obtain ⟨sg⟩ := (TwoCells.nonempty_compStruct_iff r r' g).2 hg.symm
    refine hg.symm.trans
      (Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _))
    refine he.eq_of_comp_eq (r' := Edge.id b) ?_ ?_
    · rw [← arrowBelow_comp sg, hr, hr', arrowBelow_id, eqToHom_trans, eqToHom_refl]
    · rw [hg, reassoc_of% hsq, e₁, hk, IsIso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)
  have h₂ : Truncated.HomotopyCategory.homMk r'.toTruncated ≫
      Truncated.HomotopyCategory.homMk r.toTruncated = 𝟙 _ := by
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk r'.toTruncated ≫
      Truncated.HomotopyCategory.homMk r.toTruncated)
    obtain ⟨sg⟩ := (TwoCells.nonempty_compStruct_iff r' r g).2 hg.symm
    refine hg.symm.trans
      (Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _))
    refine he'.eq_of_comp_eq (r' := Edge.id b') ?_ ?_
    · rw [← arrowBelow_comp sg, hr, hr', arrowBelow_id, eqToHom_trans, eqToHom_refl]
    · rw [hg, reassoc_of% e₁, hsq, hk, IsIso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)
  exact (isInvertibleEdge_iff_isIso_homMk r).2 ⟨_, h₁, h₂⟩

end InfinityCat
