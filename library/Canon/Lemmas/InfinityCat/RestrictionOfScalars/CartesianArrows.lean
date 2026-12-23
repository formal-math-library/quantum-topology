import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting

/-!
# Cartesian arrows for a map of coCartesian fibrations

Let `r : M ⟶ A` be an isofibration over `S`, from a coCartesian fibration to one, that preserves
coCartesian edges.  A vertical arrow of `M` has a vertical arrow of `A` into the image of its
target as its image.  When the fibre of `M` over a vertex is equivalent to the product of that of
`A` and of a quasicategory `N`, the arrows in this fibre with invertible `N`-component are final
over their images: they are Cartesian, also relative to the base (compare Lurie, *Higher topos
theory*, Propositions 4.3.1.9 and 4.3.1.10).

## Main definitions and results

* `InfinityCat.arrowImage`: the image of a vertical arrow.
* `InfinityCat.isFinalOver_arrowImage`: the Cartesian arrows are final over their images.
* `InfinityCat.isIsofibration_fibreMap`: the map of fibres is an isofibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {M A N S T : SSet.{u}} (p : A ⟶ S) (r : M ⟶ A)

/-- The map of fibres of an inner fibration over the base is an inner fibration. -/
theorem innerFibration_fibreMap [InnerFibration r] (s : S _⦋0⦌) :
    InnerFibration (fibreMap (p := r ≫ p) (q := p) r rfl s) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  have h : (u ≫ (fibre (r ≫ p) s).ι) ≫ r = (Λ[_, i] : Subcomplex.{u} _).ι ≫ v ≫ (fibre p s).ι := by
    rw [← Category.assoc _ v, ← sq.w]
    rfl
  obtain ⟨ψ, hψ, hψr⟩ := exists_inner_horn_lift r h0 hn _ _ h
  have hs : ψ ≫ r ≫ p = SSet.const s := by
    rw [reassoc_of% hψr, fibre_ι_comp, comp_const]
  refine ⟨⟨⟨Subcomplex.lift ψ (range_le_fibre _ s _ hs), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (r ≫ p) s).ι, Category.assoc, Subcomplex.lift_ι, hψ]
  · rw [← cancel_mono (fibre p s).ι, ← hψr]
    rfl

/-- The map of fibres of an isofibration over the base is an isofibration. -/
theorem isIsofibration_fibreMap [InnerFibration p] (hr : IsIsofibration r) (s : S _⦋0⦌) :
    IsIsofibration (fibreMap (p := r ≫ p) (q := p) r rfl s) := by
  obtain ⟨hM, hA, hri, hlift⟩ := hr
  have : InnerFibration (r ≫ p) := ⟨innerFibrations.comp_mem _ _ hri.mem InnerFibration.mem⟩
  refine ⟨inferInstance, inferInstance, innerFibration_fibreMap p r s, fun x y f ⟨I⟩ => ?_⟩
  obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct
    (e := f.map (fibre p s).ι) ⟨I.inv.map _, I.inv.map _, ⟨I.homInvId.map _⟩, ⟨I.invHomId.map _⟩⟩
  obtain ⟨x', e, ⟨K⟩, he⟩ := hlift x.1 y.1 (f.map (fibre p s).ι) ⟨J⟩
  have hpe : (r ≫ p).app _ e.edge = S.σ 0 s := by
    change p.app _ (r.app _ e.edge) = _
    rw [he]
    refine (congrArg (fun φ => φ.app _ f.edge) (fibre_ι_comp p s)).trans ?_
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => S.map g.op s) (Subsingleton.elim _ _)
  have hmem : e.edge ∈ (fibre (r ≫ p) s).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) hpe
  let x'' : (fibre (r ≫ p) s : SSet.{u}) _⦋0⦌ :=
    ⟨x', e.tgt_eq ▸ (fibre (r ≫ p) s).map (SimplexCategory.δ 0).op hmem⟩
  let e' : Edge x x'' := Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  refine ⟨x'', e', IsInvertibleEdge.nonempty_invStruct ?_, Subtype.ext he⟩
  refine isInvertibleEdge_subcomplex (r ≫ p) _ e' (s := s) hpe
    (fun a ha _ => mem_fibre_of_app_eq _ ha) ?_
  exact isInvertibleEdge_of_edge_eq (f := e) rfl ⟨_, _, ⟨K.homInvId⟩, ⟨K.invHomId⟩⟩

/-- The family of all vertical arrows of `M`, with its image among the vertical arrows of `A`
into values of `r`. -/
theorem exists_arrowImage :
    ∃ m : vertArrows (r ≫ p) (𝟙 M) (𝟙 M) ⟶ vertArrows p (𝟙 A) r,
      m ≫ vertArrows.π₀ p (𝟙 A) r = vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r ∧
        m ≫ vertArrows.π₁ p (𝟙 A) r = vertArrows.π₁ (r ≫ p) (𝟙 M) (𝟙 M) ∧
          vertArrows.arrow m = vertArrows.arrow (𝟙 _) ≫ r :=
  vertArrows.exists_lift _ _ _
    (by rw [← Category.assoc, vertArrows.endIncl_zero_arrow]; simp)
    (by rw [← Category.assoc, vertArrows.endIncl_one_arrow]; simp)
    (by rw [Category.assoc, vertArrows.arrow_comp_proj]; simp)

/-- The image in `A` of a vertical arrow of `M`. -/
noncomputable def arrowImage :
    vertArrows (r ≫ p) (𝟙 M) (𝟙 M) ⟶ vertArrows p (𝟙 A) r :=
  (exists_arrowImage p r).choose

/-- The source of the image is the image of the source. -/
theorem arrowImage_π₀ :
    arrowImage p r ≫ vertArrows.π₀ p (𝟙 A) r = vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r :=
  (exists_arrowImage p r).choose_spec.1

/-- The target of the image is the target. -/
theorem arrowImage_π₁ :
    arrowImage p r ≫ vertArrows.π₁ p (𝟙 A) r = vertArrows.π₁ (r ≫ p) (𝟙 M) (𝟙 M) :=
  (exists_arrowImage p r).choose_spec.2.1

/-- The cylinder of the image is the image of the cylinder. -/
theorem arrow_comp_arrowImage (m : T ⟶ vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) :
    vertArrows.arrow (m ≫ arrowImage p r) = vertArrows.arrow m ≫ r := by
  rw [vertArrows.arrow_comp, arrowImage, (exists_arrowImage p r).choose_spec.2.2,
    ← Category.assoc, ← vertArrows.arrow_comp, Category.comp_id]

/-- The edge of `M` of a vertical arrow. -/
noncomputable def vertArrowEdge (z : (vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) _⦋0⦌) : M _⦋1⦌ :=
  cylinderEdge (vertArrows.arrow (𝟙 _)) z

/-- The edge of a member of a family of vertical arrows is the edge of its cylinder there. -/
theorem vertArrowEdge_app (m : T ⟶ vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) (t : T _⦋0⦌) :
    vertArrowEdge p r (m.app _ t) = cylinderEdge (vertArrows.arrow m) t := by
  rw [vertArrowEdge, ← cylinderEdge_whiskerLeft, ← vertArrows.arrow_comp, Category.comp_id]

/-- The images of vertical arrows form an inner fibration. -/
theorem innerFibration_arrowImage [InnerFibration r] : InnerFibration (arrowImage p r) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨x₀, hx₀, hx₀r⟩ := exists_inner_horn_lift r h0 hn
    (u ≫ vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)) (v ≫ vertArrows.π₀ p (𝟙 A) r)
    (by rw [Category.assoc, ← arrowImage_π₀, reassoc_of% sq.w])
  obtain ⟨H, hH, hH', hHr⟩ := exists_lift_cylinder_horn r h0 hn
    ![x₀, v ≫ vertArrows.π₁ p (𝟙 A) r] (vertArrows.arrow u) (vertArrows.arrow v)
    (fun ε => by
      match ε with
      | 0 =>
        change _ = _ ≫ x₀
        rw [vertArrows.endIncl_zero_arrow, Category.comp_id, hx₀]
      | 1 =>
        change _ = _ ≫ v ≫ vertArrows.π₁ p (𝟙 A) r
        rw [vertArrows.endIncl_one_arrow, Category.comp_id, ← arrowImage_π₁, reassoc_of% sq.w])
    (fun ε => by
      match ε with
      | 0 =>
        change x₀ ≫ r = _
        rw [hx₀r, vertArrows.endIncl_zero_arrow, Category.comp_id]
      | 1 =>
        change (v ≫ vertArrows.π₁ p (𝟙 A) r) ≫ r = _
        rw [vertArrows.endIncl_one_arrow, Category.assoc])
    (by rw [← arrow_comp_arrowImage, sq.w, vertArrows.arrow_comp])
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M) x₀
    (v ≫ vertArrows.π₁ p (𝟙 A) r) H ((hH 0).trans (Category.comp_id _).symm)
    ((hH 1).trans (Category.comp_id _).symm)
    (by
      rw [← Category.assoc H, hHr, vertArrows.arrow_comp_proj, Category.id_comp, Category.id_comp,
        reassoc_of% hx₀r])
  refine ⟨⟨⟨m, vertArrows.hom_ext ?_ ?_ ?_, vertArrows.hom_ext ?_ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hm₀, hx₀]
  · rw [Category.assoc, hm₁, ← arrowImage_π₁, reassoc_of% sq.w]
  · rw [vertArrows.arrow_comp, hma, hH']
  · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀, hx₀r]
  · rw [Category.assoc, arrowImage_π₁, hm₁]
  · rw [arrow_comp_arrowImage, hma, hHr]

variable {p r}

/-- The vertical arrows into values of `r` form a quasicategory. -/
theorem quasicategory_vertArrows [Quasicategory M] [InnerFibration p] :
    Quasicategory (vertArrows p (𝟙 A) r) := by
  have : InnerFibration (𝟙 A ≫ p) := by rw [Category.id_comp]; infer_instance
  have := vertArrows.innerFibration_π₁ (q := p) (f₀ := 𝟙 A) (f₁ := r)
  exact quasicategory_of_innerFibration (vertArrows.π₁ p (𝟙 A) r)

/-- An arrow in a fibre whose component in `N` is invertible is final within the fibre. -/
theorem isFibrewiseFinalOver_arrowImage [InnerFibration r] [InnerFibration p]
    [Quasicategory N] (z : (vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) _⦋0⦌) {s : S _⦋0⦌}
    (hs : (r ≫ p).app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z) = s)
    {F : (fibre (r ≫ p) s : SSet.{u}) ⟶ N}
    (hE : IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl s) F))
    (hz : ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) s).obj (op ⦋1⦌),
      N.IsInvertibleEdge (F.app _ ⟨vertArrowEdge p r z, h⟩)) :
    IsFibrewiseFinalOver (arrowImage p r) (vertArrows.π₀ p (𝟙 A) r ≫ 𝟙 A ≫ p) z := by
  intro n σ τ hστ hσz hτs
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hD : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  let U : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.unionProd Λ[1, 1] D
  -- everything lies in the fibre over `s`
  have hτ : τ ≫ vertArrows.π₀ p (𝟙 A) r ≫ 𝟙 A ≫ p = SSet.const s := by
    rw [hτs]
    refine congrArg _ ?_
    rw [← hs]
    exact congrArg (p.app _) (congrArg (fun φ => φ.app _ z) (arrowImage_π₀ p r))
  have hW : vertArrows.arrow τ ≫ p = SSet.const s := by
    rw [vertArrows.arrow_comp_proj, hτ, comp_const]
  have hy : (τ ≫ vertArrows.π₁ p (𝟙 A) r) ≫ r ≫ p = SSet.const s := by
    rw [Category.assoc, vertArrows.π₁_comp_proj, hτ]
  have hg : vertArrows.arrow σ ≫ r ≫ p = SSet.const s := by
    rw [← Category.assoc, ← arrow_comp_arrowImage, hστ, vertArrows.arrow_comp, Category.assoc,
      hW, comp_const]
  let W : Δ[1] ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hW)
  let y : Δ[n + 1] ⟶ (fibre (r ≫ p) s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hy)
  let g : Δ[1] ⊗ (D : SSet.{u}) ⟶ (fibre (r ≫ p) s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hg)
  have hgy : endIncl 1 _ ≫ g = D.ι ≫ y := by
    rw [← cancel_mono (fibre (r ≫ p) s).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι, vertArrows.endIncl_one_arrow, Category.comp_id, ← arrowImage_π₁,
      reassoc_of% hστ]
  obtain ⟨f, hf₁, hf₂, hfr⟩ := exists_desc_unionProd (p := fibreMap (p := r ≫ p) (q := p) r rfl s)
    D 1 horn_one_one_ι g y W hgy
    (by
      rw [← cancel_mono (fibre p s).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι]
      change g ≫ (fibre (r ≫ p) s).ι ≫ r = _
      rw [Subcomplex.lift_ι_assoc, ← arrow_comp_arrowImage, hστ, vertArrows.arrow_comp])
    (by
      rw [← cancel_mono (fibre p s).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι]
      change y ≫ (fibre (r ≫ p) s).ι ≫ r = endIncl 1 _ ≫ _
      rw [Subcomplex.lift_ι_assoc, vertArrows.endIncl_one_arrow, Category.assoc])
  -- the component in `N`
  obtain ⟨wN, hwN₁, hwN₂⟩ := exists_extension_one_of_invertible D hD (g ≫ F) (y ≫ F)
    (by rw [← Category.assoc, hgy, Category.assoc])
    (fun m b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hD _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) := by
        have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hsurj (Fin.last (n + 1))
        refine Subtype.ext (asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_)
        exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))
      change N.IsInvertibleEdge (cylinderEdge (g ≫ F)
        (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hD _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌))
      rw [e, cylinderEdge_comp]
      have hedge : ((fibre (r ≫ p) s).ι.app _
          (cylinderEdge g (boundaryVertex n (Fin.last (n + 1))))) = vertArrowEdge p r z := by
        rw [← cylinderEdge_comp, Subcomplex.lift_ι, ← hσz, vertArrowEdge_app]
      have hmem : vertArrowEdge p r z ∈ (fibre (r ≫ p) s).obj (op ⦋1⦌) :=
        hedge ▸ (cylinderEdge g (boundaryVertex n (Fin.last (n + 1)))).2
      have he : cylinderEdge g (boundaryVertex n (Fin.last (n + 1))) =
          ⟨vertArrowEdge p r z, hmem⟩ := Subtype.ext hedge
      rw [he]
      exact hz hmem)
  have hU : ∀ v : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ U.obj (op ⦋0⦌) := fun v =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hD v.2))
  have := innerFibration_fibreMap p r s
  obtain ⟨l, hlU, hlr⟩ := hE.exists_lift_over U hU f W wN hfr
    ((Subcomplex.unionProd.isPushout _ _).hom_ext
      (by
        rw [reassoc_of% hf₁]
        exact hwN₁.symm)
      (by
        rw [reassoc_of% hf₂]
        refine Eq.trans ?_ (Category.assoc _ _ _)
        rw [show Subcomplex.unionProd.ι₂ Λ[1, 1] D ≫ U.ι = (Λ[1, 1] : Subcomplex.{u} _).ι ▷ Δ[n + 1] from rfl,
          horn_one_one_ι]
        rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1]) ▷
          Δ[n + 1] = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) from
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc, hwN₂]))
  have hl₁ : endIncl 1 Δ[n + 1] ≫ l ≫ (fibre (r ≫ p) s).ι =
      τ ≫ vertArrows.π₁ p (𝟙 A) r := by
    have h := Subcomplex.unionProd.ι₂ Λ[1, 1] D ≫= hlU
    rw [hf₂, ← Category.assoc,
      show Subcomplex.unionProd.ι₂ Λ[1, 1] D ≫ U.ι = (Λ[1, 1] : Subcomplex.{u} _).ι ▷ Δ[n + 1] from rfl,
      horn_one_one_ι,
      show (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1]) ▷
          Δ[n + 1] = snd _ _ ≫ endIncl 1 _ from
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc] at h
    let pt : Δ[n + 1] ⟶ (Λ[1, 1] : SSet.{u}) ⊗ Δ[n + 1] :=
      lift (SSet.const ⟨stdSimplex.obj₀Equiv.symm 1, by
        rw [horn_eq_iSup]
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨⟨0, by simp⟩, (stdSimplex.mem_face_iff _ _).2 fun i => by decide +revert⟩⟩) (𝟙 _)
    have h' := pt ≫= h
    rw [lift_snd_assoc, Category.id_comp, lift_snd_assoc, Category.id_comp] at h'
    rw [reassoc_of% h', Subcomplex.lift_ι]
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
    (endIncl 0 _ ≫ l ≫ (fibre (r ≫ p) s).ι) (τ ≫ vertArrows.π₁ p (𝟙 A) r)
    (l ≫ (fibre (r ≫ p) s).ι) (Category.comp_id _).symm (hl₁.trans (Category.comp_id _).symm)
    (by simp only [Category.assoc, Category.id_comp, fibre_ι_comp, comp_const])
  have hla : D.ι ≫ m = σ := by
    have hc : Δ[1] ◁ D.ι ≫ l ≫ (fibre (r ≫ p) s).ι = vertArrows.arrow σ := by
      rw [← Subcomplex.lift_ι (vertArrows.arrow σ) (range_le_fibre _ _ _ hg)]
      refine Eq.trans ?_ (congrArg (· ≫ (fibre (r ≫ p) s).ι) hf₁)
      rw [← hlU]
      rfl
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hm₀, endIncl_naturality_assoc, hc, vertArrows.endIncl_zero_arrow,
        Category.comp_id]
    · rw [Category.assoc, hm₁, ← reassoc_of% hστ, arrowImage_π₁]
    · rw [vertArrows.arrow_comp, hma, hc]
  have hWl : (l ≫ (fibre (r ≫ p) s).ι) ≫ r = vertArrows.arrow τ := by
    rw [← Subcomplex.lift_ι (vertArrows.arrow τ) (range_le_fibre _ _ _ hW)]
    exact congrArg (· ≫ (fibre p s).ι) hlr
  refine ⟨m, hla, vertArrows.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀, ← Category.assoc l, hWl,
      vertArrows.endIncl_zero_arrow, Category.comp_id]
  · rw [Category.assoc, arrowImage_π₁, hm₁]
  · rw [arrow_comp_arrowImage, hma, hWl]

/-- An arrow in a fibre whose component in `N` is invertible is final over its image. -/
theorem isFinalOver_arrowImage [Quasicategory S] [Quasicategory N] (hr : IsIsofibration r)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration (r ≫ p))
    (hmap : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (z : (vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) _⦋0⦌) {s : S _⦋0⦌}
    (hs : (r ≫ p).app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z) = s)
    {F : (fibre (r ≫ p) s : SSet.{u}) ⟶ N}
    (hE : IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl s) F))
    (hz : ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) s).obj (op ⦋1⦌),
      N.IsInvertibleEdge (F.app _ ⟨vertArrowEdge p r z, h⟩)) :
    IsFinalOver (arrowImage p r) z := by
  obtain ⟨hM, hA, hri, -⟩ := hr
  have := hp.1
  have := innerFibration_arrowImage p r
  have := quasicategory_vertArrows (p := p) (r := r)
  have hZ : HasForwardTransport
      (arrowImage p r ≫ vertArrows.π₀ p (𝟙 A) r ≫ 𝟙 A ≫ p)
      (vertArrows.IsTransportEdge (IsCoCartesianEdge (r ≫ p)) (IsCoCartesianEdge (r ≫ p))) := by
    have h := vertArrows.hasForwardTransport (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
      (by rw [Category.id_comp]; exact hq.hasForwardTransport)
      (by rw [Category.id_comp]; exact hq.hasForwardTransport) hq.hasForwardTransport
      (fun e he => he) (fun e he => he)
    rwa [reassoc_of% (arrowImage_π₀ p r), Category.id_comp, ← Category.id_comp (r ≫ p)]
  have hY : HasForwardTransport (vertArrows.π₀ p (𝟙 A) r ≫ 𝟙 A ≫ p)
      (vertArrows.IsTransportEdge (IsCoCartesianEdge p) (IsCoCartesianEdge (r ≫ p))) :=
    vertArrows.hasForwardTransport (by rw [Category.id_comp]; exact hp.hasForwardTransport)
      hq.hasForwardTransport hp.hasForwardTransport (fun e he => he) hmap
  refine isFinalOver_of_isFibrewiseFinalOver hZ hY (fun x => ⟨?_, ?_⟩) (fun e he => ⟨?_, ?_⟩)
    (isFibrewiseFinalOver_arrowImage z hs hE hz)
  · rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ_zero' hq.1 _
  · rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ_zero' hq.1 _
  · rw [show (vertArrows.π₀ p (𝟙 A) r).app _ ((arrowImage p r).app _ e) =
      r.app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ e) from
        congrArg (fun φ => φ.app _ e) (arrowImage_π₀ p r)]
    exact hmap _ he.1
  · rw [show (vertArrows.π₁ p (𝟙 A) r).app _ ((arrowImage p r).app _ e) =
      (vertArrows.π₁ (r ≫ p) (𝟙 M) (𝟙 M)).app _ e from
        congrArg (fun φ => φ.app _ e) (arrowImage_π₁ p r)]
    exact he.2

end InfinityCat
