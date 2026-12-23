import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.Stable.RightExactStable
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# Every identification with suspension comes from a section

Let `C` be a quasicategory in which every vertex is the upper left corner of a suspension square,
for example a stable one, and let `S` be an endofunctor of its homotopy category.  Suppose that
`S` of the upper left corner is naturally isomorphic to the lower right corner, over the homotopy
category of the suspension squares.  Then there is a section of the upper left corner whose
suspension functor is `S` itself, and the given isomorphism is the identity at its squares.

The last corner of a suspension square can be replaced along any invertible edge while the first
one is kept, so every vertex has a suspension square at which the isomorphism is the identity.
A section can be prescribed at the vertices, as the first corner is a trivial fibration
(compare Lurie, *Higher algebra*, Section 1.1.2).

## Main results

* `InfinityCat.exists_edge_suspensionDiagrams`: the replacement of the last corner.
* `InfinityCat.exists_section_of_iso_suspension`: the section of an identification.
* `InfinityCat.exists_section_of_iso_suspension_of_stable`: the case of a stable ∞-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A natural isomorphism from `P ⋙ S` to `Q` is the identity at the source of an arrow that `P`
sends to an identity and `Q` to the component at its target. -/
theorem exists_app_eq_eqToHom_of_map {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {P : A ⥤ B} {S : B ⥤ D} {Q : A ⥤ D} (e : P ⋙ S ≅ Q) {X Y : A} (f : X ⟶ Y)
    (h₀ : P.obj X = P.obj Y) (hP : P.map f = eqToHom h₀) (h₁ : Q.obj X = S.obj (P.obj Y))
    (hQ : Q.map f = eqToHom h₁ ≫ e.hom.app Y) : ∃ h, e.hom.app X = eqToHom h := by
  have h := e.hom.naturality f
  rw [Functor.comp_map, hP, hQ, eqToHom_map, ← Category.assoc, cancel_mono, eq_comm,
    comp_eqToHom_iff, eqToHom_trans] at h
  exact ⟨_, h⟩

variable {C : SSet.{u}}

/-- The last corner of a suspension square can be replaced along an invertible edge: there is an
edge of suspension squares that is constant at the first corner and the given edge at the last
one. -/
theorem exists_edge_suspensionDiagrams [Quasicategory C]
    (F : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) {y : C _⦋0⦌}
    (e : Edge y (((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)).app _ F))
    (he : IsInvertibleEdge e) :
    ∃ (G : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) (E : Edge G F),
      ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)).app _ E.edge =
          C.σ 0 (((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)).app _ F) ∧
        ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)).app _ E.edge = e.edge := by
  let P : Set (((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :=
    {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  have hval : ∀ a b : Fin 2, ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex a b)).app _ F =
      (homOfVertex F.1).app _ (unitSquareVertex a b) := fun a b =>
    evalAt_app_eq_homOfVertex_app F.1 (unitSquareVertex a b)
  -- the components of the edge: `e` at the last corner, constant elsewhere
  have hcomp : ∀ k : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌, ∃ (y' : C _⦋0⦌)
      (e' : Edge y' ((homOfVertex F.1).app _ k)), IsInvertibleEdge e' ∧
        (k = unitSquareVertex 1 1 → e'.edge = e.edge) ∧
          (k ≠ unitSquareVertex 1 1 → y' = (homOfVertex F.1).app _ k ∧
            e'.edge = C.σ 0 ((homOfVertex F.1).app _ k)) := fun k => by
    by_cases hk : k = unitSquareVertex 1 1
    · subst hk
      exact ⟨y, e.ofEq rfl (hval 1 1), isInvertibleEdge_of_edge_eq (f := e) rfl he,
        fun _ => rfl, fun h => absurd rfl h⟩
    · exact ⟨_, Edge.id _, isInvertibleEdge_id _, fun h => absurd h hk, fun _ => ⟨rfl, rfl⟩⟩
  choose y' e' he' h₁ h₀ using hcomp
  obtain ⟨H, hH₁, hHy, hH⟩ := exists_homotopy_of_components (homOfVertex F.1) y' e' he'
  let g : Δ[1] ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C := MonoidalClosed.curry H
  have hg : ∀ k, SSet.yonedaEquiv (g ≫ evalAt C k) = (e' k).edge := fun k => by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    exact hH k
  have hinv := isInvertibleEdge_curry_of_components H fun k => by
    obtain ⟨I⟩ := (he' k).nonempty_invStruct
    exact ⟨I.ofEq (hH k).symm⟩
  have hend : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      homOfVertex (g.app _ v) = lift (𝟙 _) (SSet.const v) ≫ H := fun v =>
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry g v).trans
      (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry H))
  -- the edge runs in the suspension squares
  have hg₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) = F.1 :=
    (homVertexEquiv _ C).symm.injective ((hend _).trans hH₁)
  have hg₀ : g.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P := by
    have hF : F.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 F.2
    have hne : ∀ a b : Fin 2, (a, b) ≠ (1, 1) →
        squareCorner C (g.app _ (stdSimplex.obj₀Equiv.symm 0)) a b = squareCorner C F.1 a b := by
      intro a b h
      refine Eq.trans ?_ (h₀ (unitSquareVertex a b) fun h' => h (Prod.ext ?_ ?_)).1
      · exact (congrArg (fun φ => φ.app _ (unitSquareVertex a b)) (hend _)).trans (hHy _)
      · exact stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h')
      · exact stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd h')
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hne 0 1 (by decide)]
      exact hF.1.1
    · exact isPushoutSquare_of_invertible (z' := homOfVertex F.1) (Edge.mk (SSet.yonedaEquiv g)
        ((δ_one_yonedaEquiv g).trans (Equiv.apply_symm_apply (homVertexEquiv _ C) _).symm)
        ((δ_zero_yonedaEquiv g).trans
          (hg₁.trans (Equiv.apply_symm_apply (homVertexEquiv _ C) _).symm))) hinv hF.1.2
    · rw [hne 1 0 (by decide)]
      exact hF.2
  have hrange : Subcomplex.range g ≤ suspensionDiagrams C :=
    range_le_fullSubcomplex (P := P) g fun v => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · exact hg₀
      · exact (vertex_mem_fullSubcomplex_iff _).1 (hg₁.symm ▸ F.2)
  let l := Subcomplex.lift g hrange
  refine ⟨_, Edge.mk (SSet.yonedaEquiv l) rfl ((δ_zero_yonedaEquiv l).trans (Subtype.ext hg₁)),
    ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp l _).symm.trans ((hg (unitSquareVertex 0 0)).trans
      ((h₀ _ fun h => absurd (stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h))
        (by decide)).2.trans (congrArg (C.σ 0) (hval 0 0).symm)))
  · exact (SSet.yonedaEquiv_comp l _).symm.trans ((hg (unitSquareVertex 1 1)).trans (h₁ _ rfl))

/-- **Every identification with suspension comes from a section.**  If every vertex of the
quasicategory `C` is the first corner of a suspension square, and `e` is a natural isomorphism, on
the homotopy category of the suspension squares, from `S` of the first corner to the last corner,
then there is a section `s` of the first corner such that the last corner of `s` induces `S` on the
homotopy category and `e` is the identity at the squares of `s`. -/
theorem exists_section_of_iso_suspension [Quasicategory C]
    (hC : ∀ x : C _⦋0⦌, ∃ F,
      ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)).app _ F = x)
    {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (e : (hoFunctor.map
        ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))).toFunctor ⋙ S ≅
      (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor) :
    ∃ s : C ⟶ (suspensionDiagrams C : SSet.{u}),
      s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C ∧
      (hoFunctor.map
        (s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor = S ∧
        ∀ x, ∃ h, e.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h := by
  let p := (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)
  let q := (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)
  -- a suspension square at which `e` is the identity
  have hG : ∀ x : C _⦋0⦌, ∃ G, p.app _ G = x ∧
      ∃ h, e.hom.app (hoObj G) = eqToHom h := fun x => by
    obtain ⟨F, rfl⟩ := hC x
    obtain ⟨y, hy⟩ := exists_hoFunctor_obj_eq C (S.obj (hoObj (p.app _ F)))
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (x := y) (y := q.app _ F)
      (eqToHom hy ≫ e.hom.app (hoObj F))
    have hinv : IsInvertibleEdge d := by
      obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk d
        (hd ▸ (eqToIso hy ≪≫ e.app (hoObj F)).isIso_hom)
      exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    obtain ⟨G, E, hE₀, hE₁⟩ := exists_edge_suspensionDiagrams F d hinv
    have h₀ : p.app _ G = p.app _ F :=
      (E.map p).src_eq.symm.trans
        ((congrArg (C.δ 1) hE₀).trans (Edge.id _).src_eq)
    have h₁ : q.app _ G = y :=
      (E.map q).src_eq.symm.trans ((congrArg (C.δ 1) hE₁).trans d.src_eq)
    have hp : (hoFunctor.map p).toFunctor.map
        (Truncated.HomotopyCategory.homMk E.toTruncated : hoObj G ⟶ hoObj F) =
          eqToHom (congrArg hoObj h₀) := by
      refine (TwoCells.eqToHom_homMk_eqToHom (Edge.id _).toTruncated
        (E.map p).toTruncated hE₀.symm (congrArg hoObj h₀) rfl).symm.trans ?_
      refine (congrArg (eqToHom _ ≫ ·) (Category.comp_id _)).trans ?_
      exact (congrArg (eqToHom _ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)
    have hq : (hoFunctor.map q).toFunctor.map
        (Truncated.HomotopyCategory.homMk E.toTruncated : hoObj G ⟶ hoObj F) =
          eqToHom ((congrArg hoObj h₁).trans hy) ≫ e.hom.app (hoObj F) := by
      refine (TwoCells.eqToHom_homMk_eqToHom d.toTruncated
        (E.map q).toTruncated hE₁.symm (congrArg hoObj h₁) rfl).symm.trans ?_
      refine (congrArg (eqToHom _ ≫ ·) ((Category.comp_id _).trans hd)).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ e.hom.app (hoObj F)) (eqToHom_trans _ _))
    exact ⟨G, h₀, exists_app_eq_eqToHom_of_map e _ _ hp _ hq⟩
  choose m hm h using hG
  obtain ⟨s, hs, hsp⟩ := IsFinalOver.exists_extension_vertices (π := p) m (𝟙 C) hm
    fun _ _ _ n σ τ h _ => isInitialOver_suspensionFirstCorner _ n σ τ h rfl
  have hid : ∀ x, ∃ h, e.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h := fun x => by
    obtain ⟨x, rfl⟩ := exists_hoFunctor_obj_eq C x
    change ∃ h, e.hom.app (hoObj (s.app _ x)) = eqToHom h
    rw [hs]
    exact h x
  refine ⟨s, hsp, ?_, hid⟩
  have hG : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map p).toFunctor = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, hsp, CategoryTheory.Functor.map_id]
    rfl
  calc (hoFunctor.map (s ≫ q)).toFunctor =
      (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map q).toFunctor := by
        rw [Functor.map_comp, Cat.Hom.comp_toFunctor]
    _ = (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map p).toFunctor ⋙ S :=
        (Functor.ext_of_iso (Functor.isoWhiskerLeft _ e) (fun x => (hid x).1)
          fun x => (hid x).2).symm
    _ = S := by rw [← Functor.assoc, hG, Functor.id_comp]

/-- In a stable ∞-category every natural isomorphism from `S` of the first corner of suspension
squares to the last corner comes from a section of the first corner. -/
theorem exists_section_of_iso_suspension_of_stable (hC : IsStableCategory C)
    {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (e : (hoFunctor.map
        ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))).toFunctor ⋙ S ≅
      (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor) :
    ∃ s : C ⟶ (suspensionDiagrams C : SSet.{u}),
      s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C ∧
      (hoFunctor.map
        (s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))).toFunctor = S ∧
        ∀ x, ∃ h, e.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h := by
  have := hC.quasicategory
  obtain ⟨σ, hσ⟩ := exists_suspensionSection hC
  exact exists_section_of_iso_suspension
    (fun x => ⟨σ.app _ x, congrArg (fun φ : C ⟶ C => φ.app _ x) hσ⟩) e

end InfinityCat
