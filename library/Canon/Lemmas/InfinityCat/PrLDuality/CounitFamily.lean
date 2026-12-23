import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal

/-!
# Families of right adjoints with their counits

For a family `F : C ⊗ K ⟶ D` a family `G : D ⊗ K ⟶ C` with a transformation `ε` from the values
of `F` at `G` to the identity is a counit family when all its arrows are terminal.  Such families
exist as soon as terminal arrows exist, extend from simplicial subsets with all the vertices, and
`G` inverts the edges in the direction of `K` when `F` does.

## Main results

* `InfinityCat.IsCounitFamily`.
* `InfinityCat.exists_isCounitFamily`, `InfinityCat.exists_isCounitFamily_extension`.
* `InfinityCat.IsCounitFamily.isInvertibleFamily`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D K K' : SSet.{u}}

/-- `G` is a family of right adjoints of `F` with counit `ε`: the arrows of `ε` are terminal. -/
structure IsCounitFamily (F : C ⊗ K ⟶ D) (G : D ⊗ K ⟶ C) (ε : (D ⊗ K) ⊗ Δ[1] ⟶ D) : Prop where
  /-- The transformation starts at the values of `F` at `G`. -/
  start : ι₀ ≫ ε = lift G (snd D K) ≫ F
  /-- The transformation ends at the objects. -/
  finish : ι₁ ≫ ε = fst D K
  /-- The arrows are terminal. -/
  terminal : ∀ x : (D ⊗ K : SSet.{u}) _⦋0⦌,
    IsTerminalArrow (memberAt F x.2) (G.app _ x) (homotopyTrace ε x)

/-- The arrow of a value of a map to `arrowsFrom` is the edge of its homotopy at the vertex. -/
theorem vertexArrow_app_eq_homotopyTrace {f : C ⟶ D} {Z : SSet.{u}} (s : Z ⟶ arrowsFrom f)
    (b : Z _⦋0⦌) : vertexArrow (s.app _ b) = homotopyTrace (arrowsFrom.homotopy s) b :=
  (vertexArrow_app s b).trans rfl

/-- A vertex of `arrowsFrom F` with the data of a terminal arrow is terminal. -/
theorem IsTerminalVertex.of_eq {F : C ⊗ K ⟶ D} {z : (arrowsFrom F) _⦋0⦌} {c : C _⦋0⦌}
    {k : K _⦋0⦌} {α : D _⦋1⦌} (hb : (arrowsFrom.base F).app _ z = (c, k)) (ha : vertexArrow z = α)
    (h : IsTerminalArrow (memberAt F k) c α) : IsTerminalVertex F z := by
  subst ha
  obtain rfl : ((arrowsFrom.base F).app _ z).1 = c := congrArg Prod.fst hb
  obtain rfl : ((arrowsFrom.base F).app _ z).2 = k := congrArg Prod.snd hb
  exact h

/-- A section of terminal arrows gives a counit family. -/
theorem isCounitFamily_of_section {F : C ⊗ K ⟶ D} {s : D ⊗ K ⟶ arrowsFrom F}
    (hs : s ≫ arrowsProj F = 𝟙 _) (ht : ∀ x, IsTerminalVertex F (s.app _ x)) :
    IsCounitFamily F (s ≫ arrowsFrom.base F ≫ fst C K) (arrowsFrom.homotopy s) := by
  have hd : s ≫ arrowsFrom.π F = fst D K := by
    have h := congrArg (· ≫ fst D K) hs
    simpa only [Category.assoc, arrowsProj, lift_fst, Category.id_comp] using h
  have hk : s ≫ arrowsFrom.base F ≫ snd C K = snd D K := by
    have h := congrArg (· ≫ snd D K) hs
    simpa only [Category.assoc, arrowsProj, lift_snd, Category.id_comp] using h
  refine ⟨?_, (arrowsFrom.ι₁_homotopy s).trans hd, fun x => ?_⟩
  · rw [arrowsFrom.ι₀_homotopy]
    refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst]
    · rw [Category.assoc, lift_snd, hk]
  · have h := ht x
    rw [IsTerminalVertex, vertexArrow_app_eq_homotopyTrace,
      show ((arrowsFrom.base F).app _ (s.app _ x)).2 = x.2 from
        (rfl : _ = (s ≫ arrowsFrom.base F ≫ snd C K).app (op ⦋0⦌) x).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) x)] at h
    exact h

/-- Counit families exist when terminal arrows exist. -/
theorem exists_isCounitFamily [Quasicategory D] {F : C ⊗ K ⟶ D} (hF : IsInvertibleFamily F)
    (hex : ∀ (k : K _⦋0⦌) (d : D _⦋0⦌), ∃ c α, D.δ 1 α = (memberAt F k).app _ c ∧ D.δ 0 α = d ∧
      IsTerminalArrow (memberAt F k) c α) :
    ∃ G ε, IsCounitFamily F G ε := by
  choose c α h₁ h₀ ht using hex
  have h₁' : ∀ x : (D ⊗ K : SSet.{u}) _⦋0⦌,
      D.δ 1 (α x.2 x.1) = F.app _ (c x.2 x.1, x.2) := fun x =>
    (h₁ x.2 x.1).trans (congrArg (fun k => F.app _ (c x.2 x.1, k)) (const_app_zero x.2 _))
  obtain ⟨s, hm, hs⟩ := exists_arrowsSection hF
    (fun x => arrowVertex (f := F) (c x.2 x.1, x.2) (α x.2 x.1) (h₁' x)) (fun x => by
      refine Prod.ext ?_ ?_
      · exact (π_app_eq (f := F) _).trans
          ((congrArg (D.δ 0) (vertexArrow_arrowVertex _ _ (h₁' x))).trans (h₀ x.2 x.1))
      · change ((arrowsFrom.base F).app _ _).2 = x.2
        exact congrArg (fun q : (C _⦋0⦌) × (K _⦋0⦌) => q.2)
          (base_arrowVertex (f := F) _ _ (h₁' x)))
    (fun x => .of_eq (base_arrowVertex _ _ (h₁' x)) (vertexArrow_arrowVertex _ _ (h₁' x))
      (ht x.2 x.1))
  exact ⟨_, _, isCounitFamily_of_section hs fun x => by
    rw [hm]
    exact .of_eq (base_arrowVertex _ _ (h₁' x)) (vertexArrow_arrowVertex _ _ (h₁' x)) (ht x.2 x.1)⟩

/-- A counit family given on a simplicial subset with all the vertices extends. -/
theorem exists_isCounitFamily_extension [Quasicategory D] {F : C ⊗ K ⟶ D}
    (hF : IsInvertibleFamily F) (A : (D ⊗ K).Subcomplex) (hA : ∀ x, x ∈ A.obj (op ⦋0⦌))
    (G₀ : (A : SSet.{u}) ⟶ C) (ε₀ : (A : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ ε₀ = lift G₀ (A.ι ≫ snd D K) ≫ F) (h₁ : ι₁ ≫ ε₀ = A.ι ≫ fst D K)
    (ht : ∀ x : (A : SSet.{u}) _⦋0⦌,
      IsTerminalArrow (memberAt F x.1.2) (G₀.app _ x) (homotopyTrace ε₀ x)) :
    ∃ G ε, IsCounitFamily F G ε ∧ A.ι ≫ G = G₀ ∧ (A.ι ▷ Δ[1]) ≫ ε = ε₀ := by
  let s₀ : (A : SSet.{u}) ⟶ arrowsFrom F := arrowsFrom.mk (lift G₀ (A.ι ≫ snd D K)) ε₀ h₀
  have hbase : s₀ ≫ arrowsFrom.base F = lift G₀ (A.ι ≫ snd D K) := arrowsFrom.mk_base _ _ _
  have ht₀ : ∀ x : (A : SSet.{u}) _⦋0⦌, IsTerminalVertex F (s₀.app _ x) := fun x =>
    .of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋0⦌)) x)
      ((vertexArrow_app_eq_homotopyTrace s₀ x).trans
        (congrArg (homotopyTrace · x) (arrowsFrom.homotopy_mk _ _ h₀))) (ht x)
  obtain ⟨s, hsA, hs⟩ := exists_arrowsSection_extension hF A hA s₀ (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, arrowsProj, lift_fst, ← arrowsFrom.ι₁_homotopy,
          arrowsFrom.homotopy_mk, h₁]
      · rw [Category.assoc, arrowsProj, lift_snd, ← Category.assoc, hbase, lift_snd])
    (fun x => ht₀ x)
  refine ⟨_, _, isCounitFamily_of_section hs fun x => ?_, ?_, ?_⟩
  · rw [show s.app _ x = s₀.app _ ⟨x, hA x⟩ from
      ConcreteCategory.congr_hom (NatTrans.congr_app hsA (op ⦋0⦌)) ⟨x, hA x⟩]
    exact ht₀ ⟨x, hA x⟩
  · rw [← Category.assoc, hsA, ← Category.assoc, hbase, lift_fst]
  · rw [← arrowsFrom.homotopy_comp, hsA, arrowsFrom.homotopy_mk]

/-- A counit family restricts along maps of the parameters. -/
theorem IsCounitFamily.restrict {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D}
    (h : IsCounitFamily F G ε) (φ : K' ⟶ K) :
    IsCounitFamily ((C ◁ φ) ≫ F) ((D ◁ φ) ≫ G) (((D ◁ φ) ▷ Δ[1]) ≫ ε) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [ι₀_comp_assoc, h.start, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
  · rw [ι₁_comp_assoc, h.finish, whiskerLeft_fst]
  · have e : memberAt ((C ◁ φ) ≫ F) x.2 = memberAt F (φ.app _ x.2) := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ?_)
      rw [lift_whiskerLeft, const_comp]
    rw [e, homotopyTrace_whiskerRight]
    exact h.terminal ((D ◁ φ).app _ x)

/-- Universality passes along an edge of the parameters with invertible values. -/
theorem exists_isHomUniversal_of_edge [Quasicategory C] [Quasicategory D] {F : C ⊗ K ⟶ D}
    (hF : IsInvertibleFamily F) {k k' : K _⦋0⦌} (e : Edge k k') {c' : C _⦋0⦌} {d : D _⦋0⦌}
    {α' : Edge ((memberAt F k').app _ c') d} (hα' : IsHomUniversal (memberAt F k') α')
    (a : Edge ((memberAt F k).app _ c') ((memberAt F k').app _ c'))
    (ha : a.edge = F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c', e.edge)) :
    ∃ α'' : Edge ((memberAt F k).app _ c') d, IsHomUniversal (memberAt F k) α'' ∧
      HomotopyCategory.homMk α''.toTruncated =
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk α'.toTruncated := by
  obtain ⟨α'', hα''⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk α'.toTruncated)
  refine ⟨α'', fun x => ?_, hα''⟩
  have hk : ∀ (l : K _⦋0⦌) (z : C _⦋0⦌), (memberAt F l).app _ z = F.app _ (z, l) := fun l z =>
    congrArg (fun p => F.app _ (z, p)) (const_app_zero l z)
  let ax : Edge ((memberAt F k).app _ x) ((memberAt F k').app _ x) :=
    ((LocalizationExistence.pairEdge (Edge.id x) e).map F).ofEq (hk k x).symm (hk k' x).symm
  have hax : IsIso (HomotopyCategory.homMk ax.toTruncated) := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_
    refine cast (congrArg D.IsInvertibleEdge ?_) (hF x e.edge)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (C.map φ.op x, e.edge)) (Subsingleton.elim _ _)
  have nat : ∀ h : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ HomotopyCategory.mk c',
      (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F k))).map h ≫
          HomotopyCategory.homMk α''.toTruncated =
        HomotopyCategory.homMk ax.toTruncated ≫
          ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F k'))).map h ≫
            HomotopyCategory.homMk α'.toTruncated) := fun h => by
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq h
    refine (congrArg (_ ≫ ·) hα'').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ HomotopyCategory.homMk α'.toTruncated) ?_).trans (Category.assoc _ _ _)))
    refine HoCat.square_congr (LocalizationExistence.homMk_square F p e) ?_ ?_ rfl ?_
    · change F.app _ (p.edge, (Edge.id k).edge) = F.app _ (p.edge, _)
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (p.edge, K.map φ.op k))
        (Subsingleton.elim _ _)
    · refine Eq.trans ?_ ha.symm
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (C.map φ.op c', e.edge))
        (Subsingleton.elim _ _)
    · change F.app _ (p.edge, (Edge.id k').edge) = F.app _ (p.edge, _)
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (p.edge, K.map φ.op k'))
        (Subsingleton.elim _ _)
  refine Eq.mpr (congrArg Function.Bijective (funext nat)) ?_
  obtain ⟨i, hi₁, hi₂⟩ := hax.out
  refine ⟨fun a b hab => (hα' x).1 ?_, fun m => ?_⟩
  · have hab' := congrArg (i ≫ ·) hab
    simp only [← Category.assoc, hi₂, Category.id_comp] at hab'
    exact hab'
  · obtain ⟨h, hh⟩ := (hα' x).2 (i ≫ m)
    exact ⟨h, (congrArg (_ ≫ ·) hh).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) hi₁).trans (Category.id_comp m)))⟩

/-- The right adjoints of a family with invertible values invert the same edges. -/
theorem IsCounitFamily.isInvertibleFamily [Quasicategory C] [Quasicategory D]
    {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D} (h : IsCounitFamily F G ε)
    (hF : IsInvertibleFamily F)
    (hex : ∀ (k : K _⦋0⦌) (d : D _⦋0⦌), ∃ c α, D.δ 1 α = (memberAt F k).app _ c ∧ D.δ 0 α = d ∧
      IsTerminalArrow (memberAt F k) c α) :
    IsInvertibleFamily G := by
  intro d e
  let k := K.δ 1 e
  let k' := K.δ 0 e
  let p : Edge (X := (D ⊗ K : SSet.{u})) (d, k) (d, k') :=
    LocalizationExistence.pairEdge (Edge.id d) (Edge.mk' e)
  let g : Edge (G.app _ (d, k)) (G.app _ (d, k')) := p.map G
  have hmem : ∀ (l : K _⦋0⦌), (memberAt F l).app _ (G.app _ (d, l)) =
      (ι₀ ≫ ε).app _ (d, l) := fun l => by
    rw [h.start]
    exact congrArg (fun q => F.app _ (G.app _ (d, l), q)) (const_app_zero l _)
  have hd : ∀ l : K _⦋0⦌, (ι₁ ≫ ε).app _ (d, l) = d := fun l => by
    rw [h.finish]
    rfl
  let α : ∀ l : K _⦋0⦌, Edge ((memberAt F l).app _ (G.app _ (d, l))) d := fun l =>
    (MapEdge.component ε rfl rfl (d, l)).ofEq (hmem l).symm (hd l)
  have hu : ∀ l, IsHomUniversal (memberAt F l) (α l) := fun l =>
    IsTerminalArrow.isHomUniversal (hex l) (α l) (h.terminal (d, l))
  have hk : ∀ (l : K _⦋0⦌) (z : C _⦋0⦌), (memberAt F l).app _ z = F.app _ (z, l) := fun l z =>
    congrArg (fun q => F.app _ (z, q)) (const_app_zero l z)
  let a : Edge ((memberAt F k).app _ (G.app _ (d, k'))) ((memberAt F k').app _ (G.app _ (d, k'))) :=
    ((LocalizationExistence.pairEdge (Edge.id (G.app _ (d, k'))) (Edge.mk' e)).map F).ofEq
      (hk k _).symm (hk k' _).symm
  obtain ⟨α'', hα'', hclass⟩ := exists_isHomUniversal_of_edge hF (Edge.mk' e) (hu k') a
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (C.map φ.op (G.app _ (d, k')), e))
      (Subsingleton.elim _ _))
  have hiso : IsIso (HomotopyCategory.homMk g.toTruncated) := by
    refine (hu k).isIso hα'' _ ?_
    -- the square of `ε` along `p`
    let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    let v : Edge ((memberAt F k).app _ (G.app _ (d, k)))
        ((memberAt F k').app _ (G.app _ (d, k'))) :=
      ((LocalizationExistence.pairEdge g (Edge.mk' e)).map F).ofEq (hk k _).symm (hk k' _).symm
    have hv : HomotopyCategory.homMk v.toTruncated =
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F k))).map
          (HomotopyCategory.homMk g.toTruncated) ≫ HomotopyCategory.homMk a.toTruncated := by
      let g₁ : Edge ((memberAt F k).app _ (G.app _ (d, k)))
          ((memberAt F k).app _ (G.app _ (d, k'))) := g.map (memberAt F k)
      refine Eq.symm ((congrArg (· ≫ _) (rfl : _ = HomotopyCategory.homMk g₁.toTruncated)).trans ?_)
      refine (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.toTruncated
        (((LocalizationExistence.pairCompStruct (Edge.CompStruct.compId g)
          (Edge.CompStruct.idComp (Edge.mk' e))).map F).ofEq ?_ rfl rfl)))
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (g.edge, K.map φ.op k)) (Subsingleton.elim _ _)
    refine ((congrArg (_ ≫ ·) hclass).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ HomotopyCategory.homMk (α k').toTruncated) hv.symm))).trans ?_
    refine Eq.trans ?_ ((congrArg (HomotopyCategory.homMk (α k).toTruncated ≫ ·)
      (HomotopyCategory.homMk_id (V := (truncation 2).obj D) d)).trans (Category.comp_id _))
    refine HoCat.square_congr (LocalizationExistence.homMk_square ε p q) ?_ ?_ ?_ ?_
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h.start (op ⦋1⦌)) p.edge)
      exact congrArg (fun y => ε.app _ (p.edge, y)) (SSet.stdSimplex.ext _ _ fun i => rfl)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ε.app _ ((D ⊗ K : SSet.{u}).map φ.op (d, k'),
        SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ε.app _ ((D ⊗ K : SSet.{u}).map φ.op (d, k),
        SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _)
    · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h.finish (op ⦋1⦌))
        p.edge).trans rfl)
      exact congrArg (fun y => ε.app _ (p.edge, y)) (SSet.stdSimplex.ext _ _ fun i => rfl)
  refine cast (congrArg C.IsInvertibleEdge ?_) ((SSet.isInvertibleEdge_iff_isIso_homMk g).2 hiso)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => G.app _ (D.map φ.op d, e)) (Subsingleton.elim _ _)

end InfinityCat
