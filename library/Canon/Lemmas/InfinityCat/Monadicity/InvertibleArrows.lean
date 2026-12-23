/-
Evaluations of invertible arrows, and colimit cocones along natural equivalences.
-/
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension

/-!
# Invertible arrows and transport of colimits

The two evaluations of the quasicategory of invertible arrows of a quasicategory are trivial
fibrations.  As these preserve and reflect colimit cocones, naturally equivalent maps carry the
same cocones to colimit cocones, and colimit cocones move along natural equivalences of diagrams.

## Main definitions and results

* `InfinityCat.invertibleArrows`, `InfinityCat.invertibleArrows.ev`
* `InfinityCat.invertibleArrows.trivialFibrations_ev`
* `InfinityCat.IsColimitCocone.comp_iff_of_areNaturallyEquivalent`
* `InfinityCat.IsColimitCocone.exists_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {K T B X Y C : SSet.{u}}

/-- The arrows of `C` that are invertible, as a full simplicial subset of `Fun(Δ[1], C)`. -/
noncomputable def invertibleArrows (C : SSet.{u}) : ((ihom Δ[1]).obj C).Subcomplex :=
  fullSubcomplex _ {G | C.IsInvertibleEdge (SSet.yonedaEquiv (homOfVertex G))}

namespace invertibleArrows

/-- The arrow that a family of maps on the interval takes at a vertex. -/
theorem homOfVertex_app (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (t : T _⦋0⦌) :
    homOfVertex (g.app _ t) =
      lift (SSet.const t) (𝟙 Δ[1]) ≫ (β_ T Δ[1]).hom ≫ uncurry g := by
  rw [homOfVertex, yonedaEquiv_symm_zero, ← const_comp, uncurry_natural_left]
  simp only [lift_whiskerLeft_assoc, comp_const]
  rw [← Category.assoc (lift (SSet.const t) _)]
  congr 1

/-- A cylinder with invertible components is a family of invertible arrows. -/
noncomputable def ofCylinder [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) : T ⟶ (invertibleArrows C : SSet.{u}) :=
  Subcomplex.lift (curry ((β_ _ _).hom ≫ H)) (range_le_fullSubcomplex _ fun t => by
    change C.IsInvertibleEdge _
    rw [homOfVertex_app, uncurry_curry, SymmetricCategory.symmetry_assoc]
    obtain ⟨I⟩ := (hH t).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩)

/-- The family of the cylinder `H`, among all arrows. -/
theorem ofCylinder_ι [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C) (hH : IsInvertibleTransformation H) :
    ofCylinder H hH ≫ (invertibleArrows C).ι = curry ((β_ _ _).hom ≫ H) :=
  Subcomplex.lift_ι _ _

/-- The evaluation of invertible arrows at an end. -/
noncomputable def ev (C : SSet.{u}) (i : Fin 2) : (invertibleArrows C : SSet.{u}) ⟶ C :=
  (invertibleArrows C).ι ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
    (ihom.ev (Δ[1] : SSet.{u})).app C

/-- An evaluation of a family of invertible arrows is the end of its cylinder. -/
theorem comp_ev (g : T ⟶ (invertibleArrows C : SSet.{u})) (i : Fin 2) :
    g ≫ ev C i = lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ T Δ[1]).hom ≫
      uncurry (g ≫ (invertibleArrows C).ι) := by
  rw [ev, ← Category.assoc, MonoidalClosed.uncurry_eq, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  congr 1

/-- The cylinder of the family of invertible arrows of a cylinder is the cylinder. -/
theorem uncurry_ofCylinder [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) :
    (β_ T Δ[1]).hom ≫ uncurry (ofCylinder H hH ≫ (invertibleArrows C).ι) = H := by
  rw [ofCylinder_ι, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The first end of the family of a cylinder. -/
theorem ofCylinder_ev_zero [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) : ofCylinder H hH ≫ ev C 0 = ι₀ ≫ H := by
  rw [comp_ev, uncurry_ofCylinder]
  congr 1

/-- The second end of the family of a cylinder. -/
theorem ofCylinder_ev_one [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) : ofCylinder H hH ≫ ev C 1 = ι₁ ≫ H := by
  rw [comp_ev, uncurry_ofCylinder]
  congr 1

/-- A cylinder extending that of a family on a simplicial subset with all the vertices gives an
extension of the family. -/
theorem exists_extension (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (u : (A : SSet.{u}) ⟶ (invertibleArrows C : SSet.{u})) (H : B ⊗ Δ[1] ⟶ C)
    (hH : (A.ι ▷ Δ[1]) ≫ H = (β_ _ _).hom ≫ uncurry (u ≫ (invertibleArrows C).ι)) :
    ∃ u' : B ⟶ (invertibleArrows C : SSet.{u}), A.ι ≫ u' = u ∧
      u' ≫ (invertibleArrows C).ι = curry ((β_ _ _).hom ≫ H) := by
  have h : A.ι ≫ curry ((β_ _ _).hom ≫ H) = u ≫ (invertibleArrows C).ι := by
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, hH,
      SymmetricCategory.symmetry_assoc, curry_uncurry]
  refine ⟨Subcomplex.lift (curry ((β_ _ _).hom ≫ H)) (range_le_fullSubcomplex _ fun b => ?_),
    (cancel_mono (invertibleArrows C).ι).1 ?_, Subcomplex.lift_ι _ _⟩
  · have hb := congrArg (fun φ : (A : SSet.{u}) ⟶ (ihom Δ[1]).obj C => φ.app _ ⟨b, hA b⟩) h
    exact hb ▸ (vertex_mem_fullSubcomplex_iff _).1 (u.app _ ⟨b, hA b⟩).2
  · exact (Category.assoc _ _ _).trans ((congrArg (A.ι ≫ ·) (Subcomplex.lift_ι _ _)).trans h)

/-- Evaluation at an end lifts the simplices of positive dimension extending given boundaries. -/
theorem exists_boundary_lift [Quasicategory C] (i : Fin 2) (n : ℕ)
    (u : (∂Δ[n + 1] : SSet.{u}) ⟶ (invertibleArrows C : SSet.{u})) (v : Δ[n + 1] ⟶ C)
    (w : u ≫ ev C i = ∂Δ[n + 1].ι ≫ v) :
    ∃ u' : Δ[n + 1] ⟶ (invertibleArrows C : SSet.{u}),
      ∂Δ[n + 1].ι ≫ u' = u ∧ u' ≫ ev C i = v := by
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
    fun b => by simp [boundary_obj_eq_univ]
  let G : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (β_ _ _).hom ≫ uncurry (u ≫ (invertibleArrows C).ι)
  have hedge : ∀ b, Nonempty (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const b) (𝟙 Δ[1]) ≫ G))).InvStruct := fun b => by
    have h := (vertex_mem_fullSubcomplex_iff _).1 (u.app _ b).2
    have e := homOfVertex_app (u ≫ (invertibleArrows C).ι) b
    change C.IsInvertibleEdge (SSet.yonedaEquiv (homOfVertex
      ((u ≫ (invertibleArrows C).ι).app _ b))) at h
    rw [e] at h
    obtain ⟨I⟩ := h
    exact ⟨I.ofEq rfl⟩
  suffices ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ C, (∂Δ[n + 1].ι ▷ Δ[1]) ≫ H = G ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = v by
    obtain ⟨H, hH, hv⟩ := this
    obtain ⟨u', h₁, h₂⟩ := exists_extension _ hA u H hH
    refine ⟨u', h₁, ?_⟩
    rw [comp_ev, h₂, uncurry_curry, SymmetricCategory.symmetry_assoc, hv]
  rw [comp_ev] at w
  fin_cases i
  · exact exists_cylinder_extension_zero _ hA G v (Eq.trans (by congr 1) w)
      fun _ _ _ _ => hedge _
  · exact exists_cylinder_extension _ hA G v (Eq.trans (by congr 1) w)
      fun _ _ _ _ => hedge _

/-- The evaluations of invertible arrows are trivial fibrations. -/
theorem trivialFibrations_ev [Quasicategory C] (i : Fin 2) :
    trivialFibrations (ev C i) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨u', h₁, h₂⟩ : ∃ u' : Δ[n] ⟶ (invertibleArrows C : SSet.{u}),
      ∂Δ[n].ι ≫ u' = u ∧ u' ≫ ev C i = v := by
    cases n with
    | zero =>
      refine ⟨ofCylinder (fst _ _ ≫ v) fun k => isInvertibleEdge_of_edge_eq
        (f := Edge.id (v.app _ k)) ?_ (isInvertibleEdge_id _), ?_, ?_⟩
      · rw [lift_fst_assoc, const_comp]
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op _) (Subsingleton.elim _ _)
      · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_
        exact absurd b.2 (by simp [boundary_zero])
      · exact (comp_ev _ i).trans ((congrArg (lift (𝟙 _) (SSet.const _) ≫ ·)
          (uncurry_ofCylinder _ _)).trans ((lift_fst_assoc _ _ v).trans (Category.id_comp v)))
    | succ n => exact exists_boundary_lift i n u v sq.w
  exact ⟨⟨{ l := u', fac_left := h₁, fac_right := h₂ }⟩⟩

/-- A map of quasicategories acts on invertible arrows. -/
noncomputable def map [Quasicategory C] [Quasicategory Y] (G : C ⟶ Y) :
    (invertibleArrows C : SSet.{u}) ⟶ (invertibleArrows Y : SSet.{u}) :=
  Subcomplex.lift ((invertibleArrows C).ι ≫ (ihom Δ[1]).map G)
    (range_le_fullSubcomplex _ fun v => by
      change Y.IsInvertibleEdge _
      rw [homOfVertex_app, uncurry_natural_right, ← Category.assoc, ← Category.assoc,
        SSet.yonedaEquiv_comp, Category.assoc, ← homOfVertex_app]
      exact LocalizationExistence.isInvertibleEdge_app G
        ((vertex_mem_fullSubcomplex_iff _).1 v.2))

/-- The action of a map commutes with evaluation. -/
theorem map_ev [Quasicategory C] [Quasicategory Y] (G : C ⟶ Y) (i : Fin 2) :
    map G ≫ ev Y i = ev C i ≫ G := by
  have h : map G ≫ (invertibleArrows Y).ι = (invertibleArrows C).ι ≫ (ihom Δ[1]).map G :=
    Subcomplex.lift_ι _ _
  rw [ev, ← Category.assoc, h, Category.assoc, ev, Category.assoc]
  refine congrArg ((invertibleArrows C).ι ≫ ·) ?_
  simp only [← Category.assoc]
  ext d x
  rfl

end invertibleArrows

/-- A cylinder lifts along a trivial fibration with prescribed lifts of its ends, the second
constant. -/
theorem exists_cylinder_lift_ends {V W : SSet.{u}} {φ : V ⟶ W} (hφ : trivialFibrations φ)
    (h : K ⊗ Δ[1] ⟶ W) (p : K ⟶ V) (z : V _⦋0⦌) (e₀ : p ≫ φ = ι₀ ≫ h)
    (e₁ : SSet.const z ≫ φ = ι₁ ≫ h) :
    ∃ l : K ⊗ Δ[1] ⟶ V, ι₀ ≫ l = p ∧ ι₁ ≫ l = SSet.const z ∧ l ≫ φ = h := by
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : K.Subcomplex)
    (fst _ _ ≫ (⊥ : K.Subcomplex).ι ≫ p) p (SSet.const z)
    (by rw [ι₀_fst_assoc])
    (by
      ext d b
      exact absurd b.2 (by simp))
  let S : (K ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d) (j : Fin 2),
      (k, endSimplex d j) ∈ S.obj d := fun d k j ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hf : f ≫ φ = S.ι ≫ h := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    obtain ⟨⟨k, t⟩, ha⟩ := a
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ha with ht | hk
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      revert j
      refine Fin.forall_fin_two.2 ⟨fun ha _ => ?_, fun ha _ => ?_⟩
      · exact (congrArg (φ.app d) (hf₀ d ⟨(k, _), ha⟩ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app e₀ d) k)
      · exact (congrArg (φ.app d) (hf₁ d ⟨(k, _), ha⟩ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) k)
    · exact absurd hk (by simp)
  have := hφ S.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq f S.ι φ h := ⟨hf⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · ext d k
    exact (congrArg (fun ψ ↦ ψ.app d ⟨(k, endSimplex d 0), hends d k 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d k
    exact (congrArg (fun ψ ↦ ψ.app d ⟨(k, endSimplex d 1), hends d k 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

open invertibleArrows

/-- Naturally equivalent maps into a quasicategory carry the same cocones to colimit cocones. -/
theorem IsColimitCocone.comp_iff_of_areNaturallyEquivalent [Quasicategory Y] {g g' : X ⟶ Y}
    (hg : AreNaturallyEquivalent g g') {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (h ≫ g) (g.app _ x) ↔ IsColimitCocone (h ≫ g') (g'.app _ x) := by
  obtain ⟨H, rfl, rfl, hH⟩ := hg
  have hx' : ι₁ ≫ h ≫ ofCylinder H hH = SSet.const ((ofCylinder H hH).app _ x) :=
    ι₁_comp_comp_eq_const _ hx
  have h₀ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 0) hx'
  have h₁ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 1) hx'
  rw [Category.assoc, ofCylinder_ev_zero, ← NatTrans.comp_app_apply, ofCylinder_ev_zero] at h₀
  rw [Category.assoc, ofCylinder_ev_one, ← NatTrans.comp_app_apply, ofCylinder_ev_one] at h₁
  exact h₀.trans h₁.symm

/-- A colimit cocone moves along a natural equivalence of diagrams to one that the same maps
carry to colimit cocones. -/
theorem IsColimitCocone.exists_of_areNaturallyEquivalent [Quasicategory C]
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) {p' : K ⟶ C}
    (hp : AreNaturallyEquivalent (ι₀ ≫ h) p') :
    ∃ (h' : K ⊗ Δ[1] ⟶ C) (x' : C _⦋0⦌), ι₀ ≫ h' = p' ∧ IsColimitCocone h' x' ∧
      ∀ (Y : SSet.{u}) [Quasicategory Y] (G : C ⟶ Y),
        IsColimitCocone (h ≫ G) (G.app _ x) → IsColimitCocone (h' ≫ G) (G.app _ x') := by
  obtain ⟨H, hH₀, rfl, hH⟩ := hp
  obtain ⟨hx, -⟩ := id hh
  let z : (invertibleArrows C : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (ofCylinder (fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const x) fun k =>
      isInvertibleEdge_of_edge_eq (f := Edge.id x) (by
        rw [lift_fst_assoc, const_comp, SSet.const_app_vertex]
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op x) (Subsingleton.elim _ _))
        (isInvertibleEdge_id _))
  have hz : (ev C 0).app _ z = x := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv ((ofCylinder_ev_zero _ _).trans (ι₀_fst_assoc _ _))).trans
      (SSet.yonedaEquiv_const x)
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_cylinder_lift_ends (trivialFibrations_ev (C := C) 0) h
    (ofCylinder H hH) z ((ofCylinder_ev_zero H hH).trans hH₀)
    ((const_comp z (ev C 0)).trans ((congrArg SSet.const hz).trans hx.symm))
  refine ⟨l ≫ ev C 1, (ev C 1).app _ z, ?_, ?_, fun Y _ G hG => ?_⟩
  · rw [← Category.assoc, hl₀, ofCylinder_ev_one]
  · have hlz : IsColimitCocone l z :=
      (isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 0) hl₁).1
        (by rwa [hl, hz])
    exact (isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 1) hl₁).2 hlz
  · have hl₁' := ι₁_comp_comp_eq_const (invertibleArrows.map G) hl₁
    have h₀ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 0) hl₁'
    have h₁ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 1) hl₁'
    rw [Category.assoc, map_ev, reassoc_of% hl, ← NatTrans.comp_app_apply, map_ev,
      NatTrans.comp_app_apply, hz] at h₀
    rw [Category.assoc, map_ev, ← NatTrans.comp_app_apply, map_ev, NatTrans.comp_app_apply] at h₁
    rw [Category.assoc]
    exact h₁.2 (h₀.1 hG)

end InfinityCat
