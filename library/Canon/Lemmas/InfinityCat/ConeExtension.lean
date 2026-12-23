import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Cones over varying diagrams extend from a colimit cone

In a quasicategory, cones given over the boundary of a simplex of diagrams extend over the
simplex as soon as the cone at the vertex `0` is a colimit cone (Lurie, *Higher topos theory*,
Proposition 4.3.2.15, for a single cone point).  The cones are moved to the diagram at the vertex
`0` along the contraction of the simplex onto it, filled there, and moved back.

## Main results

* `InfinityCat.exists_homotopyOnEnds`: a homotopy on the ends of a cylinder and on the cylinder
  over a simplicial subset, glued.
* `InfinityCat.exists_cone_extension`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {B C : SSet.{u}}

/-- An edge with an inverse is coCartesian for an inner fibration over a quasicategory (Joyal). -/
theorem isCoCartesianEdge_of_invStruct {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p]
    [Quasicategory S] {e : E _⦋1⦌} (he : Nonempty (Edge.mk' e).InvStruct) :
    IsCoCartesianEdge p e := fun n σ₀ τ w hd => by
  subst hd
  exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
    rfl rfl he

/-- Currying, evaluated. -/
theorem ev_app_curry {K Y : SSet.{u}} (g : K ⊗ Y ⟶ C) (d : SimplexCategoryᵒᵖ) (s : K.obj d)
    (y : Y.obj d) :
    ((ihom.ev K).app C).app d (s, (MonoidalClosed.curry g).app d y) = g.app d (s, y) :=
  congrArg (fun φ : K ⊗ Y ⟶ C => φ.app d (s, y))
    ((MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry g))

/-- The part of a cylinder given by its two ends and the cylinder over a simplicial subset. -/
noncomputable abbrev cylinderRim (S : B.Subcomplex) : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)

/-- All vertices of a cylinder lie in its ends. -/
theorem mem_cylinderRim_zero (S : B.Subcomplex) (b : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    b ∈ (cylinderRim S).obj (op ⦋0⦌) :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
    ((boundary_obj_eq_univ 0 1 Nat.one_pos).symm ▸ Set.mem_univ b.2))

/-- A simplex at an end of a cylinder. -/
theorem end_mem_cylinderRim (S : B.Subcomplex) (d : SimplexCategoryᵒᵖ) (b : B.obj d) (i : Fin 2) :
    (b, endSimplex d i) ∈ (cylinderRim S).obj d :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))

/-- A simplex over the simplicial subset lies in the rim. -/
theorem mem_cylinderRim (S : B.Subcomplex) {d : SimplexCategoryᵒᵖ} {b : B.obj d}
    (hb : b ∈ S.obj d) (r : (Δ[1] : SSet.{u}).obj d) : (b, r) ∈ (cylinderRim S).obj d :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)

/-- A homotopy on the rim of a cylinder, glued from homotopies on the ends and on the cylinder
over the simplicial subset. -/
theorem exists_homotopyOnEnds (S : B.Subcomplex)
    (G : Δ[1] ⊗ ((S : SSet.{u}) ⊗ Δ[1]) ⟶ C) (g₀ g₁ : Δ[1] ⊗ B ⟶ C)
    (h₀ : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (b : (S : SSet.{u}).obj d),
      G.app d (s, (b, endSimplex d 0)) = g₀.app d (s, b.1))
    (h₁ : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (b : (S : SSet.{u}).obj d),
      G.app d (s, (b, endSimplex d 1)) = g₁.app d (s, b.1)) :
    ∃ g : Δ[1] ⊗ (cylinderRim S : SSet.{u}) ⟶ C,
      (∀ d s (b : B.obj d), g.app d (s, ⟨(b, endSimplex d 0), end_mem_cylinderRim S d b 0⟩) =
        g₀.app d (s, b)) ∧
      (∀ d s (b : B.obj d), g.app d (s, ⟨(b, endSimplex d 1), end_mem_cylinderRim S d b 1⟩) =
        g₁.app d (s, b)) ∧
      ∀ d s (b : (S : SSet.{u}).obj d) r,
        g.app d (s, ⟨(b.1, r), mem_cylinderRim S b.2 r⟩) = G.app d (s, (b, r)) := by
  have e₀ : (ι₀ : (S : SSet.{u}) ⟶ _) ≫ MonoidalClosed.curry G =
      S.ι ≫ MonoidalClosed.curry g₀ := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d ⟨s, b⟩
    exact h₀ d s b
  have e₁ : (ι₁ : (S : SSet.{u}) ⟶ _) ≫ MonoidalClosed.curry G =
      S.ι ≫ MonoidalClosed.curry g₁ := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d ⟨s, b⟩
    exact h₁ d s b
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S (MonoidalClosed.curry G)
    (MonoidalClosed.curry g₀) (MonoidalClosed.curry g₁) e₀ e₁
  have hev : ∀ d s y, (MonoidalClosed.uncurry f).app d (s, y) =
      ((ihom.ev Δ[1]).app C).app d (s, f.app d y) := fun d s y =>
    congrArg (fun φ : Δ[1] ⊗ (cylinderRim S : SSet.{u}) ⟶ C => φ.app d (s, y))
      (MonoidalClosed.uncurry_eq f)
  refine ⟨MonoidalClosed.uncurry f, fun d s b => ?_, fun d s b => ?_, fun d s b r => ?_⟩
  · exact (hev d s _).trans ((congrArg (fun z => ((ihom.ev Δ[1]).app C).app d (s, z))
      (hf₀ d _ rfl)).trans (ev_app_curry _ d s _))
  · exact (hev d s _).trans ((congrArg (fun z => ((ihom.ev Δ[1]).app C).app d (s, z))
      (hf₁ d _ rfl)).trans (ev_app_curry _ d s _))
  · exact (hev d s _).trans ((congrArg (fun z => ((ihom.ev Δ[1]).app C).app d (s, z))
      (hfG d _ b.2)).trans (ev_app_curry _ d s _))

/-- Outside the rim of a cylinder the vertices run from the end `0` to the end `1`, over simplices
outside the simplicial subset. -/
theorem ends_of_not_mem_cylinderRim {S : B.Subcomplex} {n : ℕ} {b : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌}
    (hb : b ∉ (cylinderRim S).obj _) :
    stdSimplex.asOrderHom b.2 0 = 0 ∧ stdSimplex.asOrderHom b.2 (Fin.last n) = 1 ∧
      b.1 ∉ S.obj _ := by
  have h := (Subcomplex.mem_unionProd_iff _ _ b).not.1 hb
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
    by_contra h'
    exact h₁ h'
  obtain ⟨i, hi⟩ := hs 0
  obtain ⟨j, hj⟩ := hs 1
  exact ⟨le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (hj.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j))),
    h₂⟩

/-- The contraction of a simplex onto its vertex `0`: at the end `0` it is constant, at the end
`1` the identity. -/
def contractToZero (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.2 = 0 then 0 else x.1, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (h.2.trans hy.le) (Fin.zero_le _)) hx
    · exact h.1⟩

/-- At the end `0` the contraction is constant at the vertex `0`. -/
theorem contractToZero_app_zero (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d) :
    (contractToZero n).app d (y, endSimplex d 0) =
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[n] : SSet.{u}) ⟶ Δ[n]).app d y :=
  stdSimplex.ext _ _ fun _ => rfl

/-- At the end `1` the contraction is the identity. -/
theorem contractToZero_app_one (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d) :
    (contractToZero n).app d (y, endSimplex d 1) = y :=
  stdSimplex.ext _ _ fun _ => rfl

/-- At the vertex `0` the contraction is constant. -/
theorem contractToZero_app_bot (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d)
    (hy : ∀ l, stdSimplex.asOrderHom y l = 0) (s : (Δ[1] : SSet.{u}).obj d) :
    (contractToZero n).app d (y, s) = y :=
  stdSimplex.ext _ _ fun l => by
    change (if stdSimplex.asOrderHom s l = 0 then 0 else stdSimplex.asOrderHom y l) =
      stdSimplex.asOrderHom y l
    split_ifs
    · exact (hy l).symm
    · rfl

/-- **Cones extend from a colimit cone.**  In a quasicategory, cones over the restriction to a
boundary of a simplex of diagrams extend over the simplex when the cone at the vertex `0` is a
colimit cone. -/
theorem exists_cone_extension [Quasicategory C] {L : SSet.{u}} {n : ℕ}
    (a : L ⊗ Δ[n + 1] ⟶ C) (G : (L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C)
    (v : (∂Δ[n + 1] : SSet.{u}) ⟶ C) (h₀ : ι₀ ≫ G = L ◁ ∂Δ[n + 1].ι ≫ a)
    (h₁ : ι₁ ≫ G = snd _ _ ≫ v)
    (hx : IsColimitCocone ((lift (𝟙 L) (const (boundaryVertex n 0)) ▷ Δ[1]) ≫ G)
      (v.app _ (boundaryVertex n 0))) :
    ∃ (F : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ C) (w : Δ[n + 1] ⟶ C),
      (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ F = G ∧ ∂Δ[n + 1].ι ≫ w = v ∧
        ι₀ ≫ F = a ∧ ι₁ ≫ F = snd _ _ ≫ w := by
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let v₀ : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let p₀ : L ⟶ C := lift (𝟙 L) (const v₀) ≫ a
  -- the diagrams along the contraction
  let θ : Δ[1] ⊗ (L ⊗ Δ[n + 1]) ⟶ C :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ contractToZero (n + 1)) ≫ a
  have hθ₀ : ∀ d l y, θ.app d (endSimplex d 0, (l, y)) = p₀.app d l := fun d l y =>
    congrArg (fun z => a.app d (l, z)) (contractToZero_app_zero (n + 1) d y)
  have hθ₁ : ∀ d l y, θ.app d (endSimplex d 1, (l, y)) = a.app d (l, y) := fun d l y =>
    congrArg (fun z => a.app d (l, z)) (contractToZero_app_one (n + 1) d y)
  have hG₀ : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 0) = a.app d (l, y.1) :=
    fun d l y => congrArg (fun φ : L ⊗ Y ⟶ C => φ.app d (l, y)) h₀
  have hG₁ : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 1) = v.app d y :=
    fun d l y => congrArg (fun φ : L ⊗ Y ⟶ C => φ.app d (l, y)) h₁
  -- the cones at the vertex `0` of the contraction
  let S : (L ⊗ Y : SSet.{u}).Subcomplex :=
    (Subcomplex.ofSimplex v₀).preimage (snd L Y ≫ ∂Δ[n + 1].ι)
  have hS : ∀ {d} {b : (L ⊗ Y).obj d}, b ∈ S.obj d → ∀ l, stdSimplex.asOrderHom b.2.1 l = 0 := by
    intro d b hb l
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff v₀ _).1 hb
    change stdSimplex.asOrderHom ((snd L Y ≫ ∂Δ[n + 1].ι).app d b) l = 0
    rw [← hf]
    rfl
  obtain ⟨g, hg₀, hg₁, hgS⟩ := exists_homotopyOnEnds S (snd _ _ ≫ (S.ι ▷ Δ[1]) ≫ G)
    (Δ[1] ◁ (L ◁ ∂Δ[n + 1].ι) ≫ θ) (snd _ _ ≫ snd L Y ≫ v)
    (fun d s b => by
      refine (hG₀ d b.1.1 b.1.2).trans ?_
      exact congrArg (fun z => a.app d (b.1.1, z))
        (contractToZero_app_bot (n + 1) d _ (hS b.2) s).symm)
    (fun d s b => hG₁ d b.1.1 b.1.2)
  have hcases : ∀ {d} (y : (cylinderRim S : SSet.{u}).obj d),
      (∃ (b : (L ⊗ Y).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim S d b i⟩) ∨
        ∃ (b : (S : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, r), mem_cylinderRim S b.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  -- the cones over the boundary moved to the diagram at the vertex `0`
  obtain ⟨Φ, hΦg, hΦ₁, -⟩ := exists_lift_homotopy_one (p := terminal.from C) (cylinderRim S)
    (mem_cylinderRim_zero S) g G (terminal.from _)
    (by
      ext d y
      rcases hcases y with ⟨⟨l, z⟩, i, rfl⟩ | ⟨b, r, rfl⟩
      · fin_cases i
        · exact (hg₀ d _ _).trans ((hθ₁ d l z.1).trans (hG₀ d l z).symm)
        · exact (hg₁ d _ _).trans (hG₁ d l z).symm
      · exact hgS d _ b r)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    (fun m b _ hb => by
      have hlast := (ends_of_not_mem_cylinderRim hb).2.1
      refine ⟨(Edge.InvStruct.invStructId (v.app _ (Y.map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.2))).ofEq ?_⟩
      rw [Edge.id_edge]
      change C.σ 0 _ = g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), _)
      refine Eq.trans ?_ (Eq.trans (hg₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        ((L ⊗ Y : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((L ⊗ Y : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1))).symm
        (congrArg (fun z => g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z)) ?_))
      · exact (NatTrans.naturality_apply v _ _).symm
      · refine Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
        exact hlast.symm)
  have hΦ : ∀ d s (y : (cylinderRim S : SSet.{u}).obj d), Φ.app d (s, y.1) = g.app d (s, y) :=
    fun d s y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S : SSet.{u}) ⟶ C => φ.app d (s, y)) hΦg
  let G' : (L ⊗ Y) ⊗ Δ[1] ⟶ C := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Φ
  have hG'₀ : ι₀ ≫ G' = fst L Y ≫ p₀ := by
    ext d ⟨l, z⟩
    exact (hΦ d _ ⟨_, end_mem_cylinderRim S d (l, z) 0⟩).trans
      ((hg₀ d _ _).trans (hθ₀ d l z.1))
  have hG'₁ : ι₁ ≫ G' = snd L Y ≫ v := by
    ext d ⟨l, z⟩
    exact (hΦ d _ ⟨_, end_mem_cylinderRim S d (l, z) 1⟩).trans (hg₁ d _ _)
  -- the cone at the vertex `0` did not move
  let h : L ⊗ Δ[1] ⟶ C := (lift (𝟙 L) (const (boundaryVertex n 0)) ▷ Δ[1]) ≫ G
  have hG' : (lift (𝟙 L) (const (boundaryVertex n 0)) ▷ Δ[1]) ≫ G' = h := by
    ext d ⟨l, r⟩
    have hmem : ((l, (const (boundaryVertex n 0) : L ⟶ Y).app d l) : (L ⊗ Y).obj d) ∈ S.obj d :=
      (Subcomplex.mem_ofSimplex_obj_iff v₀ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
    exact (hΦ d _ ⟨_, mem_cylinderRim S hmem r⟩).trans (hgS d _ ⟨_, hmem⟩ r)
  have hx₁ := hx.1
  have hp : ι₀ ≫ h = p₀ := by
    rw [← hG', ι₀_comp_assoc, hG'₀, lift_fst_assoc, Category.id_comp]
  have hinit := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h _ hp hx₁).1 hx
  -- filled there
  obtain ⟨τ, hτ⟩ := hinit n (altSlice.lift G' v hG'₀ hG'₁) (by
    apply altSlice.obj_ext
    · change ((L ◁ SSet.yonedaEquiv.symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ G' =
        (fst L Δ[0] ▷ Δ[1]) ≫ h
      rw [← hG', ← comp_whiskerRight_assoc]
      refine congrArg (fun φ : L ⊗ Δ[0] ⟶ L ⊗ Y => φ ▷ Δ[1] ≫ G') ?_
      ext d ⟨l, z⟩
      · rfl
      · exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app d z)
          (show SSet.yonedaEquiv.symm (boundaryVertex n 0) = const (boundaryVertex n 0) from
            SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const _).symm))
          ).trans rfl
    · exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (v.app _) (Equiv.apply_symm_apply _ _)).trans (SSet.yonedaEquiv_const _).symm)))
  obtain ⟨U, w, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hUG, hwv⟩ := altSlice.eq_of_lift_eq hτ
  -- moved back
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  let e : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (Δ[1] ◁ (e ▷ Δ[1]) ≫ Φ) θ
    (snd _ _ ≫ snd _ _ ≫ w)
    (fun d s b => (hΦ d s ⟨_, end_mem_cylinderRim S d (e.app d b) 0⟩).trans (hg₀ d _ _))
    (fun d s b => ((hΦ d s ⟨_, end_mem_cylinderRim S d (e.app d b) 1⟩).trans (hg₁ d _ _)).trans
      (congrArg (fun φ : Y ⟶ C => φ.app d (e.app d b).2) hwv).symm)
  obtain ⟨Ψ, hΨk, hΨ₀, -⟩ := exists_lift_homotopy_zero (p := terminal.from C) (cylinderRim T)
    (mem_cylinderRim_zero T) k U (terminal.from _)
    (by
      ext d ⟨⟨⟨l, z⟩, r⟩, hy⟩
      rcases (Subcomplex.mem_unionProd_iff T (∂Δ[1] : Subcomplex.{u} _) ((l, z), r)).1 hy with h' | h'
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h'
        fin_cases i
        · exact (hk₀ d _ _).trans ((hθ₀ d l z).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ C => φ.app d (l, z)) hU₀).symm)
        · exact (hk₁ d _ _).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ C => φ.app d (l, z)) hU₁).symm
      · refine (hkT d _ ⟨_, h'⟩ r).trans ?_
        exact (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ C => φ.app d ((l, ⟨z, h'⟩), r)) hUG).symm)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    (fun m b _ hb => by
      obtain ⟨hzero, -, hbT⟩ := ends_of_not_mem_cylinderRim hb
      have hb0 : stdSimplex.asOrderHom b.1.2 0 = 0 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.1.2) := by
          by_contra h'
          exact hbT h'
        obtain ⟨i, hi⟩ := hs 0
        exact le_antisymm (((stdSimplex.asOrderHom b.1.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      refine isCoCartesianEdge_of_invStruct _ ⟨(Edge.InvStruct.invStructId (p₀.app _ (L.map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1))).ofEq ?_⟩
      rw [Edge.id_edge]
      let bot : (L ⊗ Δ[n + 1] : SSet.{u}) _⦋1⦌ := (L ⊗ Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((L ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1)
      change C.σ 0 _ = k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), _)
      refine Eq.trans ?_ (Eq.trans (hk₀ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) bot).symm
        (congrArg (fun z => k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z)) ?_))
      · refine (NatTrans.naturality_apply p₀ _ _).symm.trans ?_
        refine congrArg (a.app (op ⦋1⦌)) (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
          L.map φ.op (L.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1))
            (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0))) ?_)
        refine ((contractToZero_app_bot (n + 1) (op ⦋1⦌) bot.2 (fun l => hb0) _).trans ?_).symm
        exact stdSimplex.ext _ _ fun l => hb0
      · refine Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
        exact hzero.symm)
  have hΨ : ∀ d s (y : (cylinderRim T : SSet.{u}).obj d), Ψ.app d (s, y.1) = k.app d (s, y) :=
    fun d s y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim T : SSet.{u}) ⟶ C => φ.app d (s, y)) hΨk
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Ψ, w, ?_, hwv, ?_, ?_⟩
  · ext d ⟨⟨l, z⟩, r⟩
    refine (hΨ d _ ⟨_, mem_cylinderRim T (b := (l, z.1)) z.2 r⟩).trans
      ((hkT d _ ⟨(l, z.1), z.2⟩ r).trans ?_)
    exact congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ C => φ.app d ((l, z), r)) hΦ₁
  · ext d ⟨l, z⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, z) 0⟩).trans ((hk₀ d _ _).trans (hθ₁ d l z))
  · ext d ⟨l, z⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, z) 1⟩).trans (hk₁ d _ _)

end InfinityCat
