import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Restricted maps of fibres along invertible edges

Let `f : X ⟶ Y` be a map of left fibrations over a quasicategory and `e` an invertible edge of
the base. Sets of points of the fibres over the ends of `e` that correspond under transport give
weak equivalences at the same time, and so do loops at points that correspond.

## Main results

* `InfinityCat.isWeakEquivalence_restrictFull_iff_of_edge`
* `InfinityCat.isWeakEquivalence_pathsMap_iff_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations ι₀ ι₁)
open HigherCat (restrictFull pathsMap)

noncomputable section

namespace HigherCat

variable {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]

/-- Loops at a point of a set on which a map restricts to a weak equivalence. -/
theorem isWeakEquivalence_pathsMap_of_restrictFull {f : X ⟶ Y} {S : Set (X _⦋0⦌)}
    {T : Set (Y _⦋0⦌)} {h : ∀ x ∈ S, f.app _ x ∈ T}
    (hw : IsWeakEquivalence (restrictFull f h)) {x : X _⦋0⦌} (hx : x ∈ S) :
    IsWeakEquivalence (pathsMap f (SSet.const (X := Δ[0]) x) (SSet.const (X := Δ[0]) x)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := InfinityCat.kanComplex_fullSubcomplex (X := X) S
  have := InfinityCat.kanComplex_fullSubcomplex (X := Y) T
  let v : (InfinityCat.fullSubcomplex X S : SSet.{u}) _⦋0⦌ :=
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hx⟩
  have key := (isWeakEquivalence_pathsMap_restrictFull_iff f h (SSet.const v) (SSet.const v)).1
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) hw _ _)
  rw [SSet.const_comp] at key
  exact key

/-- Loops at a point give a weak equivalence of its component with that of its image. -/
theorem isWeakEquivalence_restrictFull_component {f : X ⟶ Y} {x : X _⦋0⦌}
    (hx : IsWeakEquivalence (pathsMap f (SSet.const (X := Δ[0]) x) (SSet.const (X := Δ[0]) x)))
    (h : ∀ z ∈ {z | SSet.π₀.mk z = SSet.π₀.mk x},
      f.app _ z ∈ {w | SSet.π₀.mk w = SSet.π₀.mk (f.app _ x)}) :
    IsWeakEquivalence (restrictFull f h) := by
  refine isWeakEquivalence_restrictFull f h (fun z hz z' hz' _ ↦ hz.trans hz'.symm)
    (fun w hw ↦ ⟨x, rfl, hw.symm⟩) fun z hz ↦ ?_
  refine (isWeakEquivalence_pathsMap_self_iff f ?_).2 hx
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  exact hz

end HigherCat

namespace InfinityCat

open mapOver

variable {B : SSet.{u}} [Quasicategory B] {X Y : Over B} {u v : B _⦋0⦌}

section Cylinder

variable {K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B} (h₀ : ι₀ ≫ K = SSet.const u)
  (h₁ : ι₁ ≫ K = SSet.const v)

omit [Quasicategory B] in
/-- A section over an edge joins its ends by an edge over it. -/
theorem transports_of_mapOver {W : Over B} (e : Edge u v)
    (hK : K = snd _ _ ≫ yonedaEquiv.symm e.edge) (c : Δ[0] ⟶ mapOver K W.hom) :
    Transports (edgeClass e)
      (yonedaEquiv (c ≫ precomp ι₀ h₀ W.hom ≫ (pointIso W.hom u).hom))
      (yonedaEquiv (c ≫ precomp ι₁ h₁ W.hom ≫ (pointIso W.hom v).hom)) := by
  let G : Δ[1] ⟶ W.left := lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _))
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ c) ≫ ev K W.hom
  have hG : G ≫ W.hom = yonedaEquiv.symm e.edge := by
    simp only [G, Category.assoc, ev_comp]
    rw [lift_fst_assoc, hK, lift_snd_assoc, Category.id_comp]
  have pt : ∀ (i : Fin 2) (w : B _⦋0⦌) (j : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1])
      (hj : j ≫ K = SSet.const w),
      j = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) →
      c ≫ precomp j hj W.hom ≫ (pointIso W.hom w).hom ≫ pullback.fst _ _ =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ G := by
    rintro i w j hj rfl
    simp only [pointIso, pullback.lift_fst, G, ← Category.assoc]
    have e₁ : (c ≫ precomp _ hj W.hom) ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (SSet.stdSimplex.isTerminalObj₀.from _) c ≫ (_ ◁ precomp _ hj W.hom) :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [e₁, Category.assoc, whiskerLeft_precomp_ev, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · refine CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_snd _ _)).trans
        ((lift_snd _ _).trans (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (lift_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c)
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp c))))).symm)))
  let g : Edge _ _ := Edge.mk' (yonedaEquiv G)
  have hend : ∀ (i : Fin 2) (w : B _⦋0⦌) (j : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1])
      (hj : j ≫ K = SSet.const w),
      j = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) →
      (pullback.fst W.hom (SSet.const (X := Δ[0]) w)).app _
          (yonedaEquiv (c ≫ precomp j hj W.hom ≫ (pointIso W.hom w).hom)) =
        G.app _ (stdSimplex.obj₀Equiv.symm i) := fun i w j hj h => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, pt i w j hj h, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have hG' : ∀ (i : Fin 2), G.app _ (stdSimplex.obj₀Equiv.symm i) =
      W.left.δ i.rev (yonedaEquiv G) := by
    intro i
    fin_cases i
    · exact (δ_one_yonedaEquiv G).symm
    · exact (δ_zero_yonedaEquiv G).symm
  refine Transports.of_edge e (g.ofEq ((hG' 0).symm.trans (hend 0 u ι₀ h₀ rfl).symm)
    ((hG' 1).symm.trans (hend 1 v ι₁ h₁ rfl).symm)) ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [hG, Equiv.apply_symm_apply]

end Cylinder

/-- **Restricted maps along an invertible edge.** Sets of points that correspond under transport
give weak equivalences at the same time. -/
theorem isWeakEquivalence_restrictFull_iff_of_edge (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y) (e : Edge u v) (he : IsInvertibleEdge e)
    {S₀ : Set ((pullback X.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌)}
    {S₁ : Set ((pullback X.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)}
    {T₀ : Set ((pullback Y.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌)}
    {T₁ : Set ((pullback Y.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)}
    (hS : ∀ x y, Transports (edgeClass e) x y → (x ∈ S₀ ↔ y ∈ S₁))
    (hT : ∀ x y, Transports (edgeClass e) x y → (x ∈ T₀ ↔ y ∈ T₁))
    (hf₀ : ∀ x ∈ S₀, (overFibreMap f u).app _ x ∈ T₀)
    (hf₁ : ∀ x ∈ S₁, (overFibreMap f v).app _ x ∈ T₁) :
    HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f u) hf₀) ↔
      HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f v) hf₁) := by
  obtain ⟨b, hab, hba⟩ : ∃ b, edgeClass e ≫ b = 𝟙 _ ∧ b ≫ edgeClass e = 𝟙 _ :=
    ((isInvertibleEdge_iff_isIso_class e).1 he).out
  -- the sets are unions of components
  have closed : ∀ {W : Over B}, leftFibrations W.hom →
      ∀ {A₀ : Set ((pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌)}
        {A₁ : Set ((pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)},
      (∀ x y, Transports (edgeClass e) x y → (x ∈ A₀ ↔ y ∈ A₁)) →
      (∀ x ∈ A₀, ∀ x', π₀.mk x = π₀.mk x' → x' ∈ A₀) ∧
        ∀ y ∈ A₁, ∀ y', π₀.mk y = π₀.mk y' → y' ∈ A₁ := fun {W} hW {A₀ A₁} hA ↦ by
    refine ⟨fun x hx x' h ↦ ?_, fun y hy y' h ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Transports.exists_right hW (edgeClass e) x
      exact (hA _ _ (hy.congr hW h rfl)).2 ((hA _ _ hy).1 hx)
    · obtain ⟨x, hx⟩ := Transports.exists_left hW hba y
      exact (hA _ _ (hx.congr hW rfl h)).1 ((hA _ _ hx).2 hy)
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const u := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).1]
  have h₁ : ι₁ ≫ K = SSet.const v := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).2]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e) (by simp [K, ← Category.assoc]) he
  have := hX.kanComplex_mapOver K
  have := hY.kanComplex_mapOver K
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX u
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX v
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY u
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY v
  have ends : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (precomp ι₀ h₀ W.hom ≫ (pointIso W.hom u).hom) ∧
        HigherCat.IsWeakEquivalence (precomp ι₁ h₁ W.hom ≫ (pointIso W.hom v).hom) :=
    fun {W} hW ↦ by
    have := hW.kanComplex_mapOver K
    have := hW.kanComplex_mapOver (SSet.const u : Δ[0] ⟶ B)
    have := hW.kanComplex_mapOver (SSet.const v : Δ[0] ⟶ B)
    exact ⟨((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_zero hW K h₀)).comp
        (HigherCat.isWeakEquivalence_of_isIso _),
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_one hW K hK h₁)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)⟩
  have link : ∀ {W : Over B} (z : (mapOver K W.hom) _⦋0⦌), Transports (edgeClass e)
      ((precomp ι₀ h₀ W.hom ≫ (pointIso W.hom u).hom).app _ z)
      ((precomp ι₁ h₁ W.hom ≫ (pointIso W.hom v).hom).app _ z) := fun {W} z ↦ by
    have := transports_of_mapOver h₀ h₁ e rfl (SSet.const z : Δ[0] ⟶ mapOver K W.hom)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp,
      SSet.yonedaEquiv_const] at this
  obtain ⟨hX₀, hX₁⟩ := ends hX
  obtain ⟨hY₀, hY₁⟩ := ends hY
  let F := postcomp K f.left (Over.w f)
  have nat₀ : F ≫ precomp ι₀ h₀ Y.hom ≫ (pointIso Y.hom u).hom =
      (precomp ι₀ h₀ X.hom ≫ (pointIso X.hom u).hom) ≫ overFibreMap f u := by
    rw [← Category.assoc, postcomp_precomp ι₀ h₀ f.left (Over.w f), Category.assoc,
      pointIso_hom_naturality u f.left (Over.w f), Category.assoc]
  have nat₁ : F ≫ precomp ι₁ h₁ Y.hom ≫ (pointIso Y.hom v).hom =
      (precomp ι₁ h₁ X.hom ≫ (pointIso X.hom v).hom) ≫ overFibreMap f v := by
    rw [← Category.assoc, postcomp_precomp ι₁ h₁ f.left (Over.w f), Category.assoc,
      pointIso_hom_naturality v f.left (Over.w f), Category.assoc]
  let P := (precomp ι₀ h₀ X.hom ≫ (pointIso X.hom u).hom).app (op ⦋0⦌) ⁻¹' S₀
  let Q := (precomp ι₀ h₀ Y.hom ≫ (pointIso Y.hom u).hom).app (op ⦋0⦌) ⁻¹' T₀
  have hF : ∀ z ∈ P, F.app _ z ∈ Q := fun z hz ↦ by
    change (F ≫ precomp ι₀ h₀ Y.hom ≫ (pointIso Y.hom u).hom).app _ z ∈ T₀
    rw [nat₀]
    exact hf₀ _ hz
  have wX₀ := HigherCat.isWeakEquivalence_restrictFull_preimage hX₀ (closed hX hS).1
    (S := P) fun _ ↦ Iff.rfl
  have wY₀ := HigherCat.isWeakEquivalence_restrictFull_preimage hY₀ (closed hY hT).1
    (S := Q) fun _ ↦ Iff.rfl
  have wX₁ := HigherCat.isWeakEquivalence_restrictFull_preimage hX₁ (closed hX hS).2
    (S := P) fun z ↦ hS _ _ (link z)
  have wY₁ := HigherCat.isWeakEquivalence_restrictFull_preimage hY₁ (closed hY hT).2
    (S := Q) fun z ↦ hT _ _ (link z)
  have e₀ : restrictFull F hF ≫ restrictFull (T := T₀)
        (precomp ι₀ h₀ Y.hom ≫ (pointIso Y.hom u).hom) (fun _ h ↦ h) =
      restrictFull (T := S₀) (precomp ι₀ h₀ X.hom ≫ (pointIso X.hom u).hom) (fun _ h ↦ h) ≫
        restrictFull (overFibreMap f u) hf₀ := by
    refine (cancel_mono (InfinityCat.fullSubcomplex _ T₀).ι).1 ?_
    exact congrArg ((InfinityCat.fullSubcomplex _ P).ι ≫ ·) nat₀
  have e₁ : restrictFull F hF ≫ restrictFull (T := T₁)
        (precomp ι₁ h₁ Y.hom ≫ (pointIso Y.hom v).hom) (fun z h ↦ (hT _ _ (link z)).1 h) =
      restrictFull (T := S₁) (precomp ι₁ h₁ X.hom ≫ (pointIso X.hom v).hom)
          (fun z h ↦ (hS _ _ (link z)).1 h) ≫
        restrictFull (overFibreMap f v) hf₁ := by
    refine (cancel_mono (InfinityCat.fullSubcomplex _ T₁).ι).1 ?_
    exact congrArg ((InfinityCat.fullSubcomplex _ P).ι ≫ ·) nat₁
  constructor
  · intro h
    exact wX₁.of_comp_left (e₁ ▸ (wY₀.of_comp_right (e₀.symm ▸ wX₀.comp h)).comp wY₁)
  · intro h
    exact wX₀.of_comp_left (e₀ ▸ (wY₁.of_comp_right (e₁.symm ▸ wX₁.comp h)).comp wY₀)

/-- **Loops along an invertible edge.** -/
theorem isWeakEquivalence_pathsMap_iff_of_transports (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y) (e : Edge u v) (he : IsInvertibleEdge e)
    {x : (pullback X.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    {y : (pullback X.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    (h : Transports (edgeClass e) x y) :
    HigherCat.IsWeakEquivalence
        (pathsMap (overFibreMap f u) (SSet.const (X := Δ[0]) x) (SSet.const (X := Δ[0]) x)) ↔
      HigherCat.IsWeakEquivalence
        (pathsMap (overFibreMap f v) (SSet.const (X := Δ[0]) y) (SSet.const (X := Δ[0]) y)) := by
  obtain ⟨b₀, hab₀, -⟩ : ∃ b, edgeClass e ≫ b = 𝟙 _ ∧ b ≫ edgeClass e = 𝟙 _ :=
    ((isInvertibleEdge_iff_isIso_class e).1 he).out
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX u
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX v
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY u
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY v
  have comp : ∀ {W : Over B}, leftFibrations W.hom →
      ∀ {a : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
        {b : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}, Transports (edgeClass e) a b →
      ∀ a' b', Transports (edgeClass e) a' b' →
        (a' ∈ {z | π₀.mk z = π₀.mk a} ↔ b' ∈ {z | π₀.mk z = π₀.mk b}) :=
    fun {W} hW {a b} hab a' b' hab' ↦ by
      refine ⟨fun ha ↦ (hab'.congr hW ha rfl).π₀_mk_eq hW hab, fun hb ↦ ?_⟩
      exact ((hab'.congr hW rfl hb).inv hW hab₀).π₀_mk_eq hW (hab.inv hW hab₀)
  have hf : ∀ (w : B _⦋0⦌) (a : (pullback X.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌),
      ∀ z ∈ {z | π₀.mk z = π₀.mk a}, (overFibreMap f w).app _ z ∈
        {z | π₀.mk z = π₀.mk ((overFibreMap f w).app _ a)} := fun w a z hz ↦
    congrArg (SSet.mapπ₀ (overFibreMap f w)) hz
  have key := isWeakEquivalence_restrictFull_iff_of_edge hX hY f e he (comp hX h)
    (comp hY (h.map f)) (hf u x) (hf v y)
  exact ⟨fun hw ↦ HigherCat.isWeakEquivalence_pathsMap_of_restrictFull
      (key.1 (HigherCat.isWeakEquivalence_restrictFull_component hw _)) rfl,
    fun hw ↦ HigherCat.isWeakEquivalence_pathsMap_of_restrictFull
      (key.2 (HigherCat.isWeakEquivalence_restrictFull_component hw _)) rfl⟩

end InfinityCat

end
