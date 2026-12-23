import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Fibrewise equivalences of coCartesian fibrations

A map `F : M ⟶ N` of coCartesian fibrations over a quasicategory that preserves coCartesian edges
and is an equivalence on every fibre is an equivalence (Lurie, *Higher topos theory*, 3.3.1.5).
The invertible vertical arrows `F x ⟶ n` form a simplicial set `Z` with a trivial fibration to
each of `M` and `N`, over the base: to `M` since a cylinder extends from its start when its first
component is invertible, and to `N` since an invertible arrow of a fibre is universal for an
adjoint inverse of that fibre and this passes to the whole.  The identity arrows factor `F`
through `Z`.

## Main results

* `InfinityCat.exists_trivialFibrations_of_fibrewise_equivalence`: the span.
* `InfinityCat.isEquivalence_of_fibrewise`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

open MapEdge (component)

section

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- An equivalence has an inverse with invertible transformations that satisfy a triangle
identity. -/
theorem IsEquivalence.exists_adjointInverse {A B : SSet.{u}} {f : A ⟶ B} (h : IsEquivalence f) :
    ∃ (G : B ⟶ A) (η : A ⊗ Δ[1] ⟶ A) (ε : B ⊗ Δ[1] ⟶ B), ι₀ ≫ η = 𝟙 _ ∧ ι₁ ≫ η = f ≫ G ∧
      ι₀ ≫ ε = G ≫ f ∧ ι₁ ≫ ε = 𝟙 _ ∧ IsInvertibleTransformation η ∧
      IsInvertibleTransformation ε ∧
      ∃ σ : A ⊗ Δ[2] ⟶ B, (A ◁ stdSimplex.δ 2) ≫ σ = η ≫ f ∧
        (A ◁ stdSimplex.δ 0) ≫ σ = (f ▷ Δ[1]) ≫ ε ∧
        (A ◁ stdSimplex.δ 1) ≫ σ = fst A Δ[1] ≫ f := by
  obtain ⟨hA, hB, G, h₁, h₂⟩ := h
  let C : SSet.QCat.{u} := ⟨A, hA⟩
  let D : SSet.QCat.{u} := ⟨B, hB⟩
  let Φ : C ⟶ D := ObjectProperty.homMk f
  let Ψ : D ⟶ C := ObjectProperty.homMk G
  obtain ⟨η⟩ := nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 C) (g := Φ ≫ Ψ) h₁
  obtain ⟨ε⟩ := nonempty_iso_of_areNaturallyEquivalent (f := Ψ ≫ Φ) (g := 𝟙 D) h₂
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq e.unit.hom
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq e.counit.hom
  have : IsIso (twoCell u u₀ u₁) := hu ▸ e.unit.isIso_hom
  have : IsIso (twoCell c c₀ c₁) := hc ▸ e.counit.isIso_hom
  exact ⟨G, u, c, u₀, u₁, c₀, c₁, isInvertibleTransformation_of_isIso_twoCell u u₀ u₁,
    isInvertibleTransformation_of_isIso_twoCell c c₀ c₁,
    (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1 (by rw [hu, hc]; exact e.left_triangle_hom)⟩

end

variable {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}

namespace vertArrows

/-- The vertices of vertical arrows whose arrow is invertible. -/
def invertibleArrows (q : N ⟶ S) (F : M ⟶ N) : Set ((vertArrows q F (𝟙 N)) _⦋0⦌) :=
  {z | IsInvertibleEdge (Edge.mk'
    (cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0)))}

/-- An invertible vertical arrow is final over its target within a fibre on which `F` is an
equivalence. -/
theorem isFibrewiseFinalOver_of_isInvertible [InnerFibration q] [InnerFibration (F ≫ q)]
    {z : (vertArrows q F (𝟙 N)) _⦋0⦌} (hz : z ∈ invertibleArrows q F)
    (hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s)) :
    IsFibrewiseFinalOver (π₁ q F (𝟙 N)) q z := by
  let s := q.app _ (F.app _ ((π₀ q F (𝟙 N)).app _ z))
  obtain ⟨G, η, ε, hη₀, hη₁, hε₀, hε₁, hη, -, htri⟩ := (hfib s).exists_adjointInverse
  let a := cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0)
  have ha : q.app _ a = S.σ 0 s := by
    rw [← cylinderEdge_comp, arrow_comp_proj, cylinderEdge_snd]
    simp [s]
  have ha₁ : N.δ 1 a = F.app _ ((π₀ q F (𝟙 N)).app _ z) := by
    rw [δ_one_cylinderEdge, endIncl_zero_arrow]
    simp
  have ha₀ : N.δ 0 a = (π₁ q F (𝟙 N)).app _ z := by
    rw [δ_zero_cylinderEdge, endIncl_one_arrow]
    simp
  have hmem : a ∈ (fibre q s).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) ha
  let x : (fibre (F ≫ q) s : SSet.{u}) _⦋0⦌ :=
    ⟨(π₀ q F (𝟙 N)).app _ z, mem_fibre_of_app_eq (𝟙 _) (by simp [s])⟩
  let n : (fibre q s : SSet.{u}) _⦋0⦌ :=
    ⟨(π₁ q F (𝟙 N)).app _ z, ha₀ ▸ (fibre q s).map (SimplexCategory.δ 0).op hmem⟩
  let e : Edge ((fibreMap F rfl s).app _ x) n :=
    Edge.mk ⟨a, hmem⟩ (Subtype.ext ha₁) (Subtype.ext ha₀)
  have he : IsInvertibleEdge e := by
    refine isInvertibleEdge_subcomplex q _ e (s := s) ha (fun b hb _ => mem_fibre_of_app_eq _ hb) ?_
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' a) rfl hz
  have := quasicategory_fibre (F ≫ q) s
  refine isFibrewiseFinalOver_π₁ G η ε hη₀ hη₁ hε₀ hε₁ htri z e rfl rfl rfl ?_
  have h₁ := (MapEdge.isInvertibleTransformation_iff η hη₀ hη₁).1 hη x
  have h₂ : IsIso (Truncated.HomotopyCategory.homMk (e.map G).toTruncated) := by
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (he.map G)
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (SSet.isInvertibleEdge_of_left_right _ I.homInvId I.invHomId)
  exact IsIso.comp_isIso' h₁ h₂

end vertArrows

open vertArrows

/-- A map of coCartesian fibrations that is an equivalence on the fibres factors as a section of a
trivial fibration followed by a trivial fibration, over the base. -/
theorem exists_trivialFibrations_of_fibrewise_equivalence [Quasicategory S]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s)) :
    ∃ (Z : SSet.{u}) (a : Z ⟶ M) (b : Z ⟶ N) (i : M ⟶ Z),
      (monomorphisms SSet.{u}).rlp a ∧ (monomorphisms SSet.{u}).rlp b ∧
        a ≫ F ≫ q = b ≫ q ∧ i ≫ a = 𝟙 M ∧ i ≫ b = F := by
  have := hq.1
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration q
  have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := 𝟙 N)
  let W := fullSubcomplex (vertArrows q F (𝟙 N)) (invertibleArrows q F)
  have hvert : ∀ (k : ℕ) (b : (Δ[k + 1] : SSet.{u}) _⦋0⦌),
      b ∈ (∂Δ[k + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun k b => by
    rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]
    exact Set.mem_univ _
  -- a filler in the vertical arrows stays among the invertible ones
  have hlift : ∀ (k : ℕ) (σ : (∂Δ[k + 1] : SSet.{u}) ⟶ W)
      (l : Δ[k + 1] ⟶ vertArrows q F (𝟙 N)), ∂Δ[k + 1].ι ≫ l = σ ≫ W.ι →
      ∃ l' : Δ[k + 1] ⟶ (W : SSet.{u}), ∂Δ[k + 1].ι ≫ l' = σ ∧ l' ≫ W.ι = l := fun k σ l hl => by
    refine ⟨Subcomplex.lift l (range_le_fullSubcomplex l fun y => ?_), ?_, Subcomplex.lift_ι _ _⟩
    · rw [show l.app _ y = (σ.app _ ⟨y, hvert k y⟩).1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app hl _) ⟨y, hvert k y⟩]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hvert k y⟩).2
    · rw [← cancel_mono W.ι, Category.assoc, Subcomplex.lift_ι, hl]
  -- a vertical arrow that is invertible, as a vertex
  have hvertex : ∀ (x : M _⦋0⦌) (y : N _⦋0⦌) (a : Edge (F.app _ x) y),
      q.app _ a.edge = S.σ 0 (q.app _ (F.app _ x)) → IsInvertibleEdge a →
      ∃ z : (W : SSet.{u}) _⦋0⦌, (π₀ q F (𝟙 N)).app _ z.1 = x ∧
        (π₁ q F (𝟙 N)).app _ z.1 = y := fun x y a ha hinv => by
    let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ N := fst _ _ ≫ SSet.yonedaEquiv.symm a.edge
    have hend : ∀ ε : Fin 2, endIncl ε (Δ[0] : SSet.{u}) ≫ H =
        SSet.const (N.δ ε.rev a.edge) := fun ε => by
      rw [lift_fst_assoc, SSet.const_comp]
      congr 1
      fin_cases ε
      · exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
          (by rw [Equiv.apply_symm_apply]; rfl)
      · exact (δ_zero_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
          (by rw [Equiv.apply_symm_apply]; rfl)
    obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
      (SSet.const x) (SSet.const y) H
      (by rw [hend, const_comp]; exact congrArg SSet.const a.src_eq)
      (by rw [hend, Category.comp_id]; exact congrArg SSet.const a.tgt_eq)
      (by
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ha,
          ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]
        simp)
    have hm : m = SSet.const (SSet.yonedaEquiv m) := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨⟨SSet.yonedaEquiv m, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, ?_, ?_⟩
    · refine isInvertibleEdge_of_edge_eq (f := a) ?_ hinv
      change a.edge = cylinderEdge _ _
      rw [← hm, hma, cylinderEdge, ← Category.assoc, lift_fst, Category.id_comp,
        Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, hm₀, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, hm₁, SSet.yonedaEquiv_const]
  have hb : (monomorphisms SSet.{u}).rlp (W.ι ≫ π₁ q F (𝟙 N)) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {σ τ} sq => ?_⟩
    obtain _ | k := n
    · obtain ⟨hq₀, -, G, -, h₂⟩ := hfib (q.app _ (SSet.yonedaEquiv τ))
      let y : (fibre q (q.app _ (SSet.yonedaEquiv τ)) : SSet.{u}) _⦋0⦌ :=
        ⟨SSet.yonedaEquiv τ, mem_fibre_of_app_eq (𝟙 _) (by simp)⟩
      obtain ⟨ε, hε₀, hε₁, hε⟩ := h₂
      let a : Edge (((fibreMap F rfl _).app _ (G.app _ y))) y :=
        (component ε hε₀ hε₁ y).ofEq (by simp) (by simp)
      have hq₁ : q.app _ (a.map (fibre q _).ι).edge = S.σ 0 (q.app _ (SSet.yonedaEquiv τ)) :=
        by
          obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.edge.2
          exact hf.symm.trans (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op _) (Subsingleton.elim _ _))
      have hs : q.app _ (F.app _ (G.app _ y).1) = q.app _ (SSet.yonedaEquiv τ) :=
        (vertex_mem_fibre_iff _ _ _).1 (G.app _ y).2
      obtain ⟨z, -, hz⟩ := hvertex (G.app _ y).1 (SSet.yonedaEquiv τ) (a.map (fibre q _).ι)
        (by rw [hs]; exact hq₁) (IsInvertibleEdge.map
          (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := a) rfl (hε y)) _)
      exact ⟨⟨⟨SSet.yonedaEquiv.symm z, boundary.hom_ext₀, SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hz)⟩⟩⟩
    · let z := (σ.app _ (boundaryVertex k (Fin.last (k + 1))))
      have hfin : IsFinalOver (π₁ q F (𝟙 N)) z.1 :=
        isFinalOver_of_isFibrewiseFinalOver
          (𝒵 := IsTransportEdge (IsCoCartesianEdge (F ≫ q)) (IsCoCartesianEdge q))
          (by
            rw [show π₁ q F (𝟙 N) ≫ q = π₀ q F (𝟙 N) ≫ F ≫ q by
              simpa using π₁_comp_eq (q := q) (f₀ := F) (f₁ := 𝟙 N)]
            exact vertArrows.hasForwardTransport hp.hasForwardTransport
              (by rw [Category.id_comp]; exact hq.hasForwardTransport)
              hq.hasForwardTransport hF fun _ h => h)
          hq.hasForwardTransport
          (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _,
            by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _⟩)
          (fun _ h => h.2)
          (isFibrewiseFinalOver_of_isInvertible ((vertex_mem_fullSubcomplex_iff _).1 z.2) hfib)
      obtain ⟨l, hl, hlτ⟩ := hfin k (σ ≫ W.ι) τ (by rw [Category.assoc, sq.w]) rfl
      obtain ⟨l', hl', hl'ι⟩ := hlift k σ l hl
      exact ⟨⟨⟨l', hl', by rw [reassoc_of% hl'ι, hlτ]⟩⟩⟩
  have ha : (monomorphisms SSet.{u}).rlp (W.ι ≫ π₀ q F (𝟙 N)) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {σ τ} sq => ?_⟩
    obtain _ | k := n
    · let x := SSet.yonedaEquiv τ
      obtain ⟨z, hz, -⟩ := hvertex x (F.app _ x) (Edge.id _) (σ_naturality_apply q 0 _)
        (isInvertibleEdge_id _)
      exact ⟨⟨⟨SSet.yonedaEquiv.symm z, boundary.hom_ext₀, SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hz)⟩⟩⟩
    · obtain ⟨H, hH, hH₀, hHq⟩ := exists_lift_homotopy_zero (p := q) ∂Δ[k + 1] (hvert k)
        (arrow (σ ≫ W.ι)) (τ ≫ F) (snd _ _ ≫ τ ≫ F ≫ q)
        ((endIncl_zero_arrow _).trans (by
          simp only [Category.assoc]
          rw [reassoc_of% sq.w]))
        (by
          rw [arrow_comp_proj, whiskerLeft_snd_assoc]
          simp only [Category.assoc]
          rw [reassoc_of% sq.w])
        (by rw [lift_snd_assoc, Category.id_comp, Category.assoc])
        (fun m b _ hb => by
          have hw := (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ (boundaryVertex k 0)).2
          refine isCoCartesianEdge_of_invStruct q ?_
          rw [map_const_first_boundary hb]
          obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hw
          refine ⟨I.ofEq ?_⟩
          exact (cylinderEdge_whiskerLeft_app (σ := σ ≫ W.ι) (boundaryVertex k 0)).symm)
      obtain ⟨l, hl₀, hl₁, hla⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) τ
        (endIncl 1 _ ≫ H) H hH₀ (Category.comp_id _).symm hHq
      obtain ⟨l', hl', hl'ι⟩ := hlift k σ l (vertArrows.hom_ext
        (by rw [Category.assoc, hl₀, ← sq.w, Category.assoc])
        (by
          rw [Category.assoc, hl₁]
          refine (endIncl_naturality_assoc _ _ _).trans ?_
          refine (congrArg (_ ≫ ·) hH).trans ?_
          rw [endIncl_one_arrow, Category.comp_id])
        (by rw [arrow_comp, hla, hH]))
      exact ⟨⟨⟨l', hl', by rw [reassoc_of% hl'ι, hl₀]⟩⟩⟩
  obtain ⟨i, hi₀, hi₁, hia⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F
    (snd _ _ ≫ F) (by rw [lift_snd_assoc])
    (by rw [lift_snd_assoc, Category.id_comp, Category.comp_id])
    (by rw [Category.assoc, Category.id_comp])
  refine ⟨W, W.ι ≫ π₀ q F (𝟙 N), W.ι ≫ π₁ q F (𝟙 N),
    Subcomplex.lift i (range_le_fullSubcomplex i fun x => ?_), ha, hb, ?_, ?_, ?_⟩
  · refine isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ x)) ?_ (isInvertibleEdge_id _)
    change N.σ 0 (F.app _ x) = _
    rw [← const_comp x i, arrow_comp, hia, cylinderEdge_whiskerLeft, cylinderEdge_snd]
    exact congrArg (fun w => N.σ 0 (F.app _ w)) (const_app_zero x _).symm
  · rw [Category.assoc, Category.assoc,
      show π₁ q F (𝟙 N) ≫ q = π₀ q F (𝟙 N) ≫ F ≫ q by
        simpa using π₁_comp_eq (q := q) (f₀ := F) (f₁ := 𝟙 N)]
  · rw [← Category.assoc, Subcomplex.lift_ι, hi₀]
  · rw [← Category.assoc, Subcomplex.lift_ι, hi₁]

/-- **A fibrewise equivalence of coCartesian fibrations is an equivalence.** -/
theorem isEquivalence_of_fibrewise [Quasicategory S]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s)) : IsEquivalence F := by
  obtain ⟨Z, a, b, i, ha, hb, -, hia, hib⟩ :=
    exists_trivialFibrations_of_fibrewise_equivalence hq hp hF hfib
  have := hq.1
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration q
  have : Quasicategory M := quasicategory_of_innerFibration (F ≫ q)
  have hbdy : ∀ {X Y : SSet.{u}} {f : X ⟶ Y}, (monomorphisms SSet.{u}).rlp f →
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f :=
    fun hf n => hf _ (monomorphisms.infer_property _)
  have : InnerFibration b := ⟨fun _ _ j hj => by
    obtain ⟨_, _, _⟩ := hj
    exact hb _ (monomorphisms.infer_property _)⟩
  have : Quasicategory Z := quasicategory_of_innerFibration b
  have hi : IsEquivalence i := IsEquivalence.of_comp_right
    (isEquivalence_of_trivialFibration a (hbdy ha)) (hia ▸ ⟨inferInstance, inferInstance, 𝟙 M,
      by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
      by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩)
  exact hib ▸ hi.comp (isEquivalence_of_trivialFibration b (hbdy hb))

end InfinityCat
