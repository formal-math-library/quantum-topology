/-
Restriction of lifts over a highly connected space to its base vertex.
-/
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Evaluation at the base vertex of a connected space

Let `K` be a Kan complex that fills the boundaries of dimension `1` to `d`, so that it is
`(d - 1)`-connected. Its simplices whose restrictions to dimensions below `d` are constant at a
vertex form a weakly equivalent subcomplex whose missing cells have dimension at least `d`; so
evaluation of lifts along a Kan fibration at the vertex lowers by `d` the dimension from which
boundaries lift.

* `FusionFieldTheory.basedSubcomplex`: the simplices that are constant below dimension `d`.
* `FusionFieldTheory.isWeakEquivalence_basedSubcomplex_ι`: it has the homotopy type of the space.
* `FusionFieldTheory.LiftsFrom.liftSpace_precomp_point`: the shift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {K : SSet.{u}}

/-- The simplices whose restrictions to the dimensions below `d` are constant at `v`. -/
def basedSubcomplex (v : K _⦋0⦌) (d : ℕ) : K.Subcomplex where
  obj c := {x | ∀ k < d, ∀ a : ⦋k⦌ ⟶ c.unop,
    K.map a.op x = K.map (⦋k⦌.const ⦋0⦌ 0).op v}
  map {c c'} θ x hx k hk a := by
    have h := hx k hk (a ≫ θ.unop)
    rw [op_comp, Functor.map_comp_apply] at h
    exact h

/-- A simplex of dimension below `d` of the based subcomplex is constant. -/
theorem eq_const_of_mem_basedSubcomplex {v : K _⦋0⦌} {d n : ℕ} (hn : n < d) {x : K _⦋n⦌}
    (hx : x ∈ (basedSubcomplex v d).obj (op ⦋n⦌)) : x = K.map (⦋n⦌.const ⦋0⦌ 0).op v := by
  have h := hx n hn (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- The constant simplices belong to the based subcomplex. -/
theorem const_mem_basedSubcomplex (v : K _⦋0⦌) (d : ℕ) (c : SimplexCategoryᵒᵖ) :
    K.map (c.unop.const ⦋0⦌ 0).op v ∈ (basedSubcomplex v d).obj c := fun _ _ a =>
  (Functor.map_comp_apply K (c.unop.const ⦋0⦌ 0).op a.op v).symm.trans
    (congrArg (fun b => K.map b v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))

/-- The simplex of a subcomplex given by a member, read in the whole. -/
theorem yonedaEquiv_symm_comp_ι {n : ℕ} (S : K.Subcomplex) (x : K _⦋n⦌)
    (hx : x ∈ S.obj (op ⦋n⦌)) :
    SSet.yonedaEquiv.symm (⟨x, hx⟩ : (S : SSet.{u}) _⦋n⦌) ≫ S.ι = SSet.yonedaEquiv.symm x :=
  SSet.yonedaEquiv_symm_comp _ _

/-- A simplex of dimension at least `d` whose boundary is based is based. -/
theorem yonedaEquiv_mem_basedSubcomplex {v : K _⦋0⦌} {d n : ℕ} (hn : d ≤ n) (σ : Δ[n] ⟶ K)
    {a : (∂Δ[n] : SSet.{u}) ⟶ (basedSubcomplex v d : SSet.{u})}
    (h : ∂Δ[n].ι ≫ σ = a ≫ (basedSubcomplex v d).ι) :
    SSet.yonedaEquiv σ ∈ (basedSubcomplex v d).obj (op ⦋n⦌) := by
  intro k hk b
  let s : (Δ[n] : SSet.{u}) _⦋k⦌ := SSet.stdSimplex.objEquiv.symm b
  have hs : s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) := by
    intro hsurj
    have := Fintype.card_le_of_surjective _ hsurj
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
    omega
  have e : K.map b.op (SSet.yonedaEquiv σ) = σ.app _ s := by
    conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv σ]
    rfl
  rw [e, show σ.app _ s = (a.app _ ⟨s, hs⟩).1 from congrArg (fun φ => φ.app _ ⟨s, hs⟩) h]
  exact eq_const_of_mem_basedSubcomplex hk (a.app _ ⟨s, hs⟩).2

/-- The based subcomplex of a Kan complex is a Kan complex. -/
theorem kanComplex_basedSubcomplex [SSet.KanComplex K] (v : K _⦋0⦌) (d : ℕ) :
    SSet.KanComplex (basedSubcomplex v d : SSet.{u}) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a b sq
  let E := basedSubcomplex v d
  by_cases hn : n < d
  · refine ⟨⟨{ l := SSet.yonedaEquiv.symm ⟨_, const_mem_basedSubcomplex v d (op ⦋n + 1⦌)⟩
               fac_left := ?_
               fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩
    refine SSet.horn.hom_ext _ _ fun j hj => Subtype.ext ?_
    refine Eq.trans ?_ (eq_const_of_mem_basedSubcomplex hn (a.app _ (SSet.horn.face i j hj)).2).symm
    exact (Functor.map_comp_apply K _ _ v).symm.trans
      (congrArg (fun b => K.map b v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  · obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (a ≫ E.ι)
    have hmem : SSet.yonedaEquiv g ∈ E.obj (op ⦋n + 1⦌) := by
      intro k hk b
      let s : (Δ[n + 1] : SSet.{u}) _⦋k⦌ := SSet.stdSimplex.objEquiv.symm b
      have hs : s ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) := by
        intro hsurj
        classical
        have h := Finset.card_le_card (s := Finset.univ.erase i)
          (t := Finset.univ.image (SSet.stdSimplex.asOrderHom s)) fun x hx => by
          rcases (Set.eq_univ_iff_forall.1 hsurj x) with hx' | hx'
          · obtain ⟨y, hy⟩ := hx'
            exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy⟩
          · exact absurd hx' (Finset.ne_of_mem_erase hx)
        have h' := h.trans Finset.card_image_le
        simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, SimplexCategory.len_mk] at h'
        omega
      have e : K.map b.op (SSet.yonedaEquiv g) = g.app _ s := by
        conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv g]
        rfl
      rw [e, show g.app _ s = (a.app _ ⟨s, hs⟩).1 from congrArg (fun φ => φ.app _ ⟨s, hs⟩) hg.symm]
      exact eq_const_of_mem_basedSubcomplex hk (a.app _ ⟨s, hs⟩).2
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm ⟨_, hmem⟩
               fac_left := ?_
               fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩
    refine (cancel_mono E.ι).1 ?_
    rw [Category.assoc, yonedaEquiv_symm_comp_ι, Equiv.symm_apply_apply, hg]

variable [SSet.KanComplex K]

/-- **The based subcomplex has the homotopy type of the space** when the boundaries of dimension
`1` to `d` are filled. -/
theorem isWeakEquivalence_basedSubcomplex_ι (v : K _⦋0⦌) (d : ℕ)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{u}) ⟶ K,
      ∃ g : Δ[k] ⟶ K, ∂Δ[k].ι ≫ g = F) :
    IsWeakEquivalence (basedSubcomplex v d).ι := by
  let E := basedSubcomplex v d
  have := kanComplex_basedSubcomplex v d
  have := fibration_hoPullback_snd E.ι (𝟙 K)
  have hrlp : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (hoPullback.snd E.ι (𝟙 K)) := by
    intro n
    refine ⟨fun {a σ} sq => ?_⟩
    let A : SSet.{u} := (∂Δ[n] : SSet.{u})
    let P : (Δ[1] : SSet.{u}) ⊗ A ⟶ K := uncurry (a ≫ hoPullback.path E.ι (𝟙 K))
    have hP : ∀ i : Fin 2, pathSpace.incl A i ≫ P =
        a ≫ hoPullback.path E.ι (𝟙 K) ≫ pathSpace.ev K i := fun i => by
      rw [← pathSpace.comp_ev, Category.assoc]
    have hP₀ : pathSpace.incl A 0 ≫ P = (a ≫ hoPullback.fst E.ι (𝟙 K)) ≫ E.ι := by
      rw [hP, ← hoPullback.condition₀, Category.assoc]
    have hP₁ : pathSpace.incl A 1 ≫ P = ∂Δ[n].ι ≫ σ := by
      rw [hP, ← hoPullback.condition₁, Category.comp_id, sq.w]
    have hincl : ∀ (X : SSet.{u}) (i : Fin 2),
        lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
          (β_ X (Δ[1] : SSet.{u})).hom = pathSpace.incl X i := fun X i => by
      ext c y <;> rfl
    suffices ∃ (y : Δ[n] ⟶ (E : SSet.{u})) (L : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ K),
        pathSpace.incl _ 0 ≫ L = y ≫ E.ι ∧ pathSpace.incl _ 1 ≫ L = σ ∧
          (Δ[1] : SSet.{u}) ◁ ∂Δ[n].ι ≫ L = P ∧
          ∂Δ[n].ι ≫ y = a ≫ hoPullback.fst E.ι (𝟙 K) by
      obtain ⟨y, L, e₀, e₁, eA, hy⟩ := this
      refine CommSq.HasLift.mk'
        { l := hoPullback.mk y σ (curry L)
            (by rw [pathSpace.comp_ev, uncurry_curry, e₀])
            (by rw [pathSpace.comp_ev, uncurry_curry, e₁, Category.comp_id])
          fac_left := ?_
          fac_right := hoPullback.mk_snd _ _ _ _ _ }
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.mk_fst, hy]
      · rw [Category.assoc, hoPullback.mk_snd, sq.w]
      · rw [Category.assoc, hoPullback.mk_path]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        exact eA
    by_cases hn : n < d
    · -- below dimension `d` the boundary is constant and the prism has a filler
      let y : Δ[n] ⟶ (E : SSet.{u}) :=
        SSet.yonedaEquiv.symm ⟨_, const_mem_basedSubcomplex v d (op ⦋n⦌)⟩
      have hy : ∂Δ[n].ι ≫ y = a ≫ hoPullback.fst E.ι (𝟙 K) := by
        obtain _ | n := n
        · ext
        · refine SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective (Subtype.ext ?_)
          refine Eq.trans ?_ (eq_const_of_mem_basedSubcomplex (by omega : n < d)
            (SSet.yonedaEquiv (SSet.boundary.ι j ≫ a ≫ hoPullback.fst E.ι (𝟙 K))).2).symm
          rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
          refine (congrArg (fun z => ((E : SSet.{u}).δ j z).1)
            (Equiv.apply_symm_apply _ _)).trans ?_
          exact (Functor.map_comp_apply K _ _ v).symm.trans
            (congrArg (fun b => K.map b v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      have hlift : HasLiftingProperty sq₁₂.ι (terminal.from K) := by
        refine (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ (restrictSquare _ _)).2
          ((hasLiftingProperty_restrictFib_swap _ _ _).1 ((hasLiftingProperty_unionProd_iff _ _ _).1
            (hasLiftingProperty_prism _ ⟨fun {F b} sq => ?_⟩)))
        obtain ⟨g, hg⟩ := hK (n + 1) (by omega) hn F
        exact ⟨⟨{ l := g, fac_left := hg, fac_right := terminal.hom_ext _ _ }⟩⟩
      have w : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A ≫ P =
          (∂Δ[1] : SSet.{u}) ◁ ∂Δ[n].ι ≫ boundaryOneTensorDesc (y ≫ E.ι) σ := by
        rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, hP₀, hP₁,
          reassoc_of% hy, Category.assoc]
      have hd : CommSq (sq₁₂.isPushout.desc P (boundaryOneTensorDesc (y ≫ E.ι) σ) w) sq₁₂.ι
          (terminal.from K) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (L := hd.lift)
        (by
          have h := congrArg (sq₁₂.inr ≫ ·) hd.fac_left
          simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
          exact h.trans (sq₁₂.isPushout.inr_desc _ _ _))
      refine ⟨y, hd.lift, e₀, e₁, ?_, hy⟩
      have h := congrArg (sq₁₂.inl ≫ ·) hd.fac_left
      simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
      exact h.trans (sq₁₂.isPushout.inl_desc _ _ _)
    · -- from dimension `d` on, extend the homotopy backwards
      obtain ⟨G, -, hG, hG₁⟩ := exists_lift_cylinder_of_mono (p := terminal.from K) ∂Δ[n].ι
        (terminal.from _) ((β_ A (Δ[1] : SSet.{u})).hom ≫ P) 1 σ (terminal.hom_ext _ _)
        (terminal.hom_ext _ _) (by rw [← Category.assoc (lift _ _), hincl, hP₁])
      let σ' : Δ[n] ⟶ K :=
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ G
      have hσ : ∂Δ[n].ι ≫ σ' = (a ≫ hoPullback.fst E.ι (𝟙 K)) ≫ E.ι := by
        rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hG,
          ← Category.assoc (lift _ _), hincl, hP₀]
      refine ⟨SSet.yonedaEquiv.symm ⟨_, yonedaEquiv_mem_basedSubcomplex (le_of_not_gt hn) σ' hσ⟩,
        (β_ (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫ G, ?_, ?_, ?_, ?_⟩
      · rw [yonedaEquiv_symm_comp_ι, Equiv.symm_apply_apply, ← hincl]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl
      · rw [← hincl]
        simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hG₁
      · ext c x
        exact congrArg (fun φ => φ.app c (x.2, x.1)) hG
      · refine (cancel_mono E.ι).1 ?_
        rw [Category.assoc, yonedaEquiv_symm_comp_ι, Equiv.symm_apply_apply, hσ]
  have h₁ := isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence E.ι (isWeakEquivalence_id K)
  let s : (E : SSet.{u}) ⟶ hoPullback E.ι (𝟙 K) :=
    hoPullback.lift (show 𝟙 _ ≫ E.ι = E.ι ≫ 𝟙 K by simp)
  have hs : IsWeakEquivalence s :=
    h₁.of_comp_right (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id _)
  have h₂ : IsWeakEquivalence (hoPullback.snd E.ι (𝟙 K)) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ => by
      have : (MorphismProperty.monomorphisms SSet.{u}).rlp (hoPullback.snd E.ι (𝟙 K)) := by
        rw [SSet.rlp_monomorphisms]
        rintro _ _ _ ⟨m⟩
        exact hrlp m
      exact this i (MorphismProperty.monomorphisms.infer_property i)
  have := hs.comp h₂
  rwa [hoPullback.lift_snd] at this

variable {X B : SSet.{u}}

/-- **Evaluation at the base vertex**: for a Kan fibration `q` that lifts against boundaries from
dimension `N` on, the restriction of lifts of `f : K ⟶ B` to the vertex lifts from `N - d` on. -/
theorem LiftsFrom.liftSpace_precomp_point [SSet.KanComplex B] {q : X ⟶ B} [Fibration q] {N : ℕ}
    (hq : LiftsFrom q N) (v : K _⦋0⦌) (d : ℕ)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{u}) ⟶ K,
      ∃ g : Δ[k] ⟶ K, ∂Δ[k].ι ≫ g = F)
    {f : K ⟶ B} {f' : Δ[0] ⟶ B} (h : SSet.yonedaEquiv.symm v ≫ f = f') :
    LiftsFrom (CobordismLow.liftSpace.precomp (SSet.yonedaEquiv.symm v) q h) (N - d) := by
  intro m hm
  let E := basedSubcomplex v d
  let u : Δ[0] ⟶ (E : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨_, const_mem_basedSubcomplex v d (op ⦋0⦌)⟩
  let L := SSet.Subcomplex.range u
  have : Mono u := ⟨fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : IsIso (SSet.Subcomplex.toRange u) := by
    have : Mono (SSet.Subcomplex.toRange u) :=
      mono_of_mono_fac (SSet.Subcomplex.toRange_ι u)
    exact isIso_of_mono_of_epi _
  have hu : u ≫ E.ι = SSet.yonedaEquiv.symm v := by
    refine (yonedaEquiv_symm_comp_ι E _ _).trans (congrArg _ ?_)
    rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op (Subsingleton.elim _ _),
      Functor.map_id_apply]
  have h₁ : SSet.Subcomplex.toRange u ≫ L.ι ≫ E.ι ≫ f = f' := by
    rw [← Category.assoc, SSet.Subcomplex.toRange_ι, ← Category.assoc, hu, h]
  have e : CobordismLow.liftSpace.precomp (SSet.yonedaEquiv.symm v) q h =
      CobordismLow.liftSpace.precomp E.ι q rfl ≫ CobordismLow.liftSpace.precomp L.ι q rfl ≫
        CobordismLow.liftSpace.precomp (SSet.Subcomplex.toRange u) q h₁ := by
    rw [← cancel_mono (CobordismLow.liftSpace q f').ι]
    simp only [Category.assoc, CobordismLow.liftSpace.precomp_ι,
      reassoc_of% CobordismLow.liftSpace.precomp_ι]
    have hc : SSet.yonedaEquiv.symm v = SSet.Subcomplex.toRange u ≫ L.ι ≫ E.ι := by
      rw [← Category.assoc, SSet.Subcomplex.toRange_ι, hu]
    rw [hc, MonoidalClosed.pre_map, MonoidalClosed.pre_map, NatTrans.comp_app, NatTrans.comp_app,
      Category.assoc]
  have hL : ∀ (n : ℕ) (x : (E : SSet.{u}).nonDegenerate n), x.1 ∉ L.obj _ → d ≤ n := by
    intro n x hx
    by_contra hn
    refine hx ⟨SSet.stdSimplex.objEquiv.symm (⦋n⦌.const ⦋0⦌ 0), Subtype.ext ?_⟩
    refine Eq.trans ?_ (eq_const_of_mem_basedSubcomplex (by omega) x.1.2).symm
    exact (Functor.map_comp_apply K _ _ v).symm.trans
      (congrArg (fun b => K.map b v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  have hw := isWeakEquivalence_basedSubcomplex_ι v d hK
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp E.ι q hw (f := f) rfl
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  have : HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
      (CobordismLow.leibnizMap L.ι q) := hq.restrictFib L d hL m hm
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp_of_leibnizMap L.ι q
    (f := E.ι ≫ f) rfl (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp (SSet.Subcomplex.toRange u) q
    (isWeakEquivalence_of_isIso _) h₁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  rw [e]
  infer_instance

end FusionFieldTheory
