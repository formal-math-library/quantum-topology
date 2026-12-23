import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# Colimit cones decompose along jointly invertible edges

Let `p : X ⟶ nerve D` be a coCartesian fibration and `F` a cone over a cone `γ` in `D` with apex
`m`.  If colimit cones of the fibre over `m` are colimit cones over `p`, `F` is a colimit cone
over `p` as soon as its transport to the apex is a colimit cone of the fibre.  The
latter is detected by maps out of the fibre that are jointly an equivalence, and its image under
the functor associated to the arrow at the apex of a map of cones `θ : γ ⟶ γ'` is a colimit cone
as soon as the transport of `F` along `θ` is one (compare Lurie, *Higher topos theory*,
Proposition 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_comp_ι`
* `InfinityCat.NerveCone.isColimitOver_of_pi_lift`
* `InfinityCat.NerveCone.IsColimitOver.comp_transformation`
* `InfinityCat.NerveCone.isColimitOver_apex_of_transport`
* `InfinityCat.NerveCone.isColimitOver_of_apex`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

/-- The ends of a family of homotopies, taken in either order. -/
theorem atEnd_lift_atEnd {J Z : SSet.{u}} (L : Δ[1] ⊗ (J ⊗ Δ[1]) ⟶ Z) (i j : Fin 2) :
    atEnd i (lift (snd _ _) (fst _ _) ≫ atEnd j L) =
      atEnd j (Δ[1] ◁ lift (𝟙 J) (const (stdSimplex.obj₀Equiv.symm i)) ≫ L) := by
  simp only [atEnd, ← Category.assoc]
  refine congrArg (· ≫ L) ?_
  simp

variable {K : Type u} [Category.{v} K]

/-- A colimit cone over `p` that lies in a fibre is a colimit cone of the fibre. -/
theorem isColimitOver_of_comp_ι {X S T : SSet.{max u v}} {p : X ⟶ S} {s : S _⦋0⦌}
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p s : SSet.{max u v})}
    (hF : IsColimitOver p (F ≫ (fibre p s).ι)) (hT : IsTerminal T)
    (π : (fibre p s : SSet.{max u v}) ⟶ T) : IsColimitOver π F := by
  intro r f w _ hf
  obtain ⟨G, hG, hGp⟩ := hF r (f ≫ (fibre p s).ι) (SSet.const s)
    ((Category.assoc _ _ _).trans (((congrArg (f ≫ ·) (fibre_ι_comp p s)).trans
      (comp_const _ _)).trans (comp_const _ _).symm))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fibre p s).ι) hf))
  refine ⟨Subcomplex.lift G (range_le_fibre p s G hGp), ?_, hT.hom_ext _ _⟩
  rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, hG]

/-- Colimit cones are detected by maps that are jointly an equivalence. -/
theorem isColimitOver_of_pi_lift {C T : SSet.{max u v}} {I : Type*}
    {Y : I → SSet.{max u v}} [HasProduct Y] (E : ∀ i, C ⟶ Y i) (hE : IsEquivalence (Pi.lift E))
    {F : nerve (Join K (Fin 1)) ⟶ C} (hT : IsTerminal T) (π : C ⟶ T)
    (h : ∀ i, IsColimitOver (terminal.from (Y i)) (F ≫ E i)) : IsColimitOver π F := by
  intro r f w _ hf
  choose G hG using fun i ↦ h i r (f ≫ E i) (terminal.from _) (terminal.hom_ext _ _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E i) hf))
  obtain ⟨G', _, hG', -⟩ := hE.exists_extension_rel (rim K (r + 1)) vertex_mem_rim f (Pi.lift G)
    (Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, (hG i).1])
  exact ⟨G', hG', hT.hom_ext _ _⟩

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- A transformation with coCartesian components sends colimit cones at its start to colimit
cones at its end. -/
theorem IsColimitOver.comp_transformation [InnerFibration p] {A : SSet.{max u v}}
    (Φ : A ⊗ Δ[1] ⟶ X)
    (hΦ : ∀ k, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ Φ)))
    {a : nerve (Join K (Fin 1)) ⟶ A} (h : IsColimitOver p (a ≫ ι₀ ≫ Φ)) :
    IsColimitOver p (a ≫ ι₁ ≫ Φ) := by
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X := Δ[1] ◁ a ≫ lift (snd _ _) (fst _ _) ≫ Φ
  have h₀ : atEnd 0 H = a ≫ ι₀ ≫ Φ := by
    ext d b
    rfl
  have h₁ : atEnd 1 H = a ≫ ι₁ ≫ Φ := by
    ext d b
    rfl
  rw [← h₁]
  refine IsColimitOver.atEnd_one_of_nerve (Eq.mpr (congrArg (IsColimitOver p) h₀) h) fun b ↦ ?_
  rw [component_comp]
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) ?_) (hΦ (a.app _ b))
  rw [component, ← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- The map of a whiskered transformation. -/
theorem nerveHomotopy_whiskerRight {J J' : Type u} [Category.{v} J] [Category.{v} J']
    {A B : J ⥤ J'} (α : A ⟶ B) (Φ : J' ⥤ D) :
    nerveHomotopy (Functor.whiskerRight α Φ) = nerveHomotopy α ≫ nerveMap Φ := by
  have h : transformationFunctor (Functor.whiskerRight α Φ) = transformationFunctor α ⋙ Φ := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, z⟩
      fin_cases i <;> rfl
    · rintro ⟨i, z⟩ ⟨i', z'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases i'
      · refine heq_of_eq ?_
        change (𝟙 (Φ.obj (A.obj z))) ≫ Φ.map (A.map g) = Φ.map (𝟙 (A.obj z) ≫ A.map g)
        simp
      · exact heq_of_eq (Φ.map_comp (α.app z) (B.map g)).symm
      · exact absurd (leOfHom f) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      · refine heq_of_eq ?_
        change (𝟙 (Φ.obj (B.obj z))) ≫ Φ.map (B.map g) = Φ.map (𝟙 (B.obj z) ≫ B.map g)
        simp
  ext d ⟨x, s⟩
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor.prod' x ⋙ ·) h

/-- The end of the contraction of a cone onto its apex. -/
theorem ι₁_nerveHomotopy_toPosition (K : Type u) [Category.{v} K] :
    ι₁ ≫ nerveHomotopy (toPosition K 0) =
      SSet.const (nerveEquiv.symm (Join.right 0) : (nerve (Join K (Fin 1))) _⦋0⦌) := by
  rw [ι₁_nerveHomotopy, ← nerveMap_const]
  exact congrArg nerveMap (functor_ext_right _ ((Functor.const _).obj (Join.right 0)) (fun _ ↦ 0)
    (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)) fun _ ↦ rfl)

/-- **Transports commute.**  If a coCartesian transport of a cone `F` along a map of cones
`θ : γ ⟶ γ'` is a colimit cone over `p`, so is the image of the transport of `F` to the apex of
`γ` under an associated functor of the arrow of `θ` at the apex. -/
theorem isColimitOver_apex_of_transport (hp : IsCoCartesianFibration p)
    {γ γ' : Join K (Fin 1) ⥤ D} (θ : γ ⟶ γ') {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X}
    (hH : ∀ v, IsCoCartesianEdge p (component H v)) (hHp : H ≫ p = leftHomotopy θ)
    {G : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X}
    (hG : ∀ v, IsCoCartesianEdge p (component G v)) (hGp : G ≫ p = toApex γ)
    (h₀ : atEnd 0 H = atEnd 0 G)
    {G₁ : nerve (Join K (Fin 1)) ⟶
      (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{max u v})}
    (hG₁ : G₁ ≫ (fibre p _).ι = atEnd 1 G)
    {E : (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{max u v}) ⟶
      fibre p (nerveEquiv.symm (γ'.obj (.right 0)))}
    (hE : IsAssociatedFunctor p (nerve.edgeMk (θ.app (.right 0))) E)
    (hend : IsColimitOver p (atEnd 1 H)) :
    IsColimitOver p (G₁ ≫ E ≫ (fibre p (nerveEquiv.symm (γ'.obj (.right 0)))).ι) := by
  have := hp.1
  obtain ⟨Φ, ⟨hΦp, hΦ⟩, hΦ₀, hΦ₁⟩ := hE
  let J : SSet.{max u v} := nerve (Join K (Fin 1))
  let v₀ : J _⦋0⦌ := nerveEquiv.symm (Join.right 0)
  let c : J ⊗ Δ[1] ⟶ J := nerveHomotopy (toPosition K 0)
  let W : Δ[1] ⊗ (J ⊗ Δ[1]) ⟶ nerve D := Δ[1] ◁ c ≫ leftHomotopy θ
  let a : J ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ G
  let g₁ : Δ[1] ⊗ J ⟶ X := Δ[1] ◁ G₁ ≫ lift (snd _ _) (fst _ _) ≫ Φ
  let S₀ : J.Subcomplex := ⊥
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀ (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ a) H g₁
    (fun d _ b => b.2.elim) (fun d _ b => b.2.elim)
  let e (i : Fin 2) : J ⟶ (cylinderRim S₀ : SSet.{max u v}) :=
    Subcomplex.lift (lift (𝟙 J) (const (stdSimplex.obj₀Equiv.symm i))) (by
      rintro d _ ⟨b, rfl⟩
      exact end_mem_cylinderRim S₀ d b i)
  have he₀ : Δ[1] ◁ e 0 ≫ g = H := by
    ext d ⟨r, b⟩
    exact hg₀ d r b
  have he₁ : Δ[1] ◁ e 1 ≫ g = g₁ := by
    ext d ⟨r, b⟩
    exact hg₁ d r b
  have hcases : ∀ {d} (y : (cylinderRim S₀ : SSet.{max u v}).obj d),
      ∃ (b : J.obj d) (i : Fin 2), (e i).app d b = y := fun {d} y ↦ by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi.symm)⟩
    · exact h.elim
  have hext : ∀ {Z : SSet.{max u v}} {A B : Δ[1] ⊗ (cylinderRim S₀ : SSet.{max u v}) ⟶ Z},
      (∀ i, Δ[1] ◁ e i ≫ A = Δ[1] ◁ e i ≫ B) → A = B := fun {Z A B} h ↦ by
    ext d ⟨r, y⟩
    obtain ⟨b, i, rfl⟩ := hcases y
    exact congrArg (fun ψ : Δ[1] ⊗ J ⟶ Z ↦ ψ.app d (r, b)) (h i)
  have hι : ∀ i, e i ≫ (cylinderRim S₀).ι =
      lift (𝟙 J) (const (stdSimplex.obj₀Equiv.symm i)) := fun i ↦ Subcomplex.lift_ι _ _
  have hW : ∀ i, Δ[1] ◁ e i ≫ Δ[1] ◁ (cylinderRim S₀).ι ≫ W =
      Δ[1] ◁ (lift (𝟙 J) (const (stdSimplex.obj₀Equiv.symm i)) ≫ c) ≫ leftHomotopy θ := fun i ↦ by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hι, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hΦ' : lift (snd _ _) (fst _ _) ≫ Φ ≫ p =
      fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (θ.app (Join.right 0))).edge := by
    rw [hΦp, lift_snd_assoc]
  have hv : lift (𝟙 Δ[1]) (const v₀) ≫ leftHomotopy θ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (θ.app (Join.right 0))).edge :=
    SSet.yonedaEquiv.eq_symm_apply.2 (component_leftHomotopy θ (Join.right 0))
  obtain ⟨L, hLp, hLg, hL₀, hL⟩ := hp.exists_transport_of_mono (cylinderRim S₀).ι a W g
    (by
      refine (atEnd_whiskerLeft 0 c _).trans ?_
      rw [atEnd_zero_leftHomotopy, Category.assoc, hGp, ← nerveHomotopy_whiskerRight]
      ext d ⟨b, r⟩
      rfl)
    (hext (Fin.forall_fin_two.2 ⟨by
        rw [hW, ← Category.assoc, he₀, hHp]
        change leftHomotopy θ = Δ[1] ◁ (ι₀ ≫ nerveHomotopy (toPosition K 0)) ≫ leftHomotopy θ
        rw [ι₀_nerveHomotopy]
        ext d ⟨r, b⟩
        rfl, by
        rw [hW, ← Category.assoc, he₁]
        change (Δ[1] ◁ G₁ ≫ _) ≫ p = Δ[1] ◁ (ι₁ ≫ nerveHomotopy (toPosition K 0)) ≫ leftHomotopy θ
        rw [ι₁_nerveHomotopy_toPosition, Category.assoc, Category.assoc, hΦ',
          whiskerLeft_fst_assoc, ← hv]
        ext d ⟨r, b⟩
        rfl⟩))
    (by
      ext d y
      obtain ⟨b, i, rfl⟩ := hcases y
      fin_cases i
      · exact (hg₀ d _ b).trans (congrArg (fun ψ : J ⟶ X ↦ ψ.app d b) h₀)
      · refine (hg₁ d _ b).trans ?_
        refine (congrArg (fun ψ : (fibre p _ : SSet.{max u v}) ⟶ X ↦ ψ.app d (G₁.app d b))
          hΦ₀).trans ?_
        exact congrArg (fun ψ : J ⟶ X ↦ ψ.app d b) hG₁)
    (fun k ↦ by
      obtain ⟨b, i, rfl⟩ := hcases k
      change IsCoCartesianEdge p (component g ((e i).app _ b))
      rw [← component_comp g (e i) b]
      fin_cases i
      · exact Eq.mpr (congrArg (fun ψ ↦ IsCoCartesianEdge p (component ψ b)) he₀) (hH b)
      · refine Eq.mpr (congrArg (fun ψ ↦ IsCoCartesianEdge p (component ψ b)) he₁) ?_
        rw [component_comp]
        refine Eq.mpr (congrArg (IsCoCartesianEdge p) ?_) (hΦ (G₁.app _ b))
        rw [component, ← Category.assoc, comp_lift, lift_snd, lift_fst])
  let H₂ : Δ[1] ⊗ J ⟶ X := lift (snd _ _) (fst _ _) ≫ atEnd 1 L
  have hcomp : ∀ (φ : J ⊗ Δ[1] ⟶ X) (k : J _⦋0⦌),
      component (lift (snd _ _) (fst _ _) ≫ φ) k =
        φ.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]))) := fun φ k ↦ by
    rw [component, ← Category.assoc, comp_lift, lift_snd, lift_fst, SSet.yonedaEquiv_comp]
  have hH₂ : ∀ k, IsCoCartesianEdge p (component H₂ k) := fun k ↦ by
    rw [hcomp]
    refine SegalFiller.isCoCartesianEdge_atEnd_one hp.1 L hL _ ?_
    rw [show atEnd 0 L = a from hL₀, ← hcomp]
    refine Eq.mpr (congrArg (fun ψ ↦ IsCoCartesianEdge p (component ψ k)) ?_) (hG k)
    ext d ⟨r, b⟩
    rfl
  have hH₂₀ : atEnd 0 H₂ = atEnd 1 H := by
    rw [← he₀, ← hLg, ← MonoidalCategory.whiskerLeft_comp_assoc, hι]
    exact atEnd_lift_atEnd L 0 1
  have hH₂₁ : atEnd 1 H₂ = G₁ ≫ E ≫ (fibre p _).ι := by
    rw [← hΦ₁]
    have h : atEnd 1 H₂ = atEnd 1 g₁ := by
      rw [← he₁, ← hLg, ← MonoidalCategory.whiskerLeft_comp_assoc, hι]
      exact atEnd_lift_atEnd L 1 1
    rw [h]
    ext d b
    rfl
  rw [← hH₂₁]
  exact IsColimitOver.atEnd_one_of_nerve (Eq.mpr (congrArg (IsColimitOver p) hH₂₀) hend) hH₂

/-- **Colimit cones are detected at the apex.**  If colimit cones of the fibre over the apex are
colimit cones over `p`, a cone is a colimit cone over `p` as soon as its transports to the apex are
colimit cones of the fibre. -/
theorem isColimitOver_of_apex (hp : IsCoCartesianFibration p)
    {γ : Join K (Fin 1) ⥤ D} {F : nerve (Join K (Fin 1)) ⟶ X} (hF : F ≫ p = nerveMap γ)
    (hfib : ∀ F₁ : nerve (Join K (Fin 1)) ⟶
        (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{max u v}),
      IsColimitOver (terminal.from _) F₁ → IsColimitOver p (F₁ ≫ (fibre p _).ι))
    (hcol : ∀ G : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X, (∀ v, IsCoCartesianEdge p (component G v)) →
      G ≫ p = toApex γ → atEnd 0 G = F →
      ∀ F₁ : nerve (Join K (Fin 1)) ⟶
          (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{max u v}),
        F₁ ≫ (fibre p _).ι = atEnd 1 G → IsColimitOver (terminal.from _) F₁) :
    IsColimitOver p F := by
  obtain ⟨G, hGp, hG₀, hG⟩ := hp.exists_transport_homotopy F (toApex γ)
    ((atEnd_zero_leftHomotopy _).trans hF.symm)
  have hG₁ : atEnd 1 G ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))) :=
    (Category.assoc _ _ _).trans ((congrArg _ hGp).trans (atEnd_one_toApex γ))
  let F₁ := Subcomplex.lift (atEnd 1 G) (range_le_fibre p _ _ hG₁)
  have h₁ : F₁ ≫ (fibre p _).ι = atEnd 1 G := Subcomplex.lift_ι _ _
  exact Eq.mp (congrArg (IsColimitOver p) hG₀) (isColimitOver_of_toApex hp γ hG hGp
    (Eq.mp (congrArg (IsColimitOver p) h₁) (hfib F₁ (hcol G hG hGp hG₀ F₁ h₁))))

end InfinityCat.NerveCone
