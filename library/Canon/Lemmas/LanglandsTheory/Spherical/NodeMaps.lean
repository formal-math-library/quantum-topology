import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# Morphisms of chains from maps at two nodes

When every node is a restriction of one of two nodes, and a restriction of a third when it is one
of both, maps of the bundles at the three nodes that commute with restriction extend to a
morphism of chains.

## Main results

* `LanglandsTheory.exists_chainHom_of_nodes`: the morphism.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, w} X G}
  {o : A.operation ⟶ B.operation} {g : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom g ≫ A.points (FactorisationOperation.labelMap o i)}

/-- A map of the bundles at a node that fits with one at a node restricting to it. -/
private abbrev Fits {N n : ChainNode B.operation} (h : N ≤ n)
    (θ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N))
      (B.torsor N) (A.torsor (N.lift o)))
    (φ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp n))
      (B.torsor n) (A.torsor (n.lift o))) : Prop :=
  φ.hom ≫ (A.restrict (ChainNode.lift_monotone o h)).hom = (B.restrict h).hom ≫ θ.hom

/-- Restriction commutes with the maps of the discs of lifts. -/
theorem functionsTestHom_lift_square {n n' : ChainNode B.operation} (h : n ≤ n') :
    functionsTestHom X (ChainPoint.liftDiscHom o g hp n') ≫
        functionsTestHom X (ChainNode.discHom A.disjoint (ChainNode.lift_monotone o h)) =
      functionsTestHom X (ChainNode.discHom B.disjoint h) ≫
        functionsTestHom X (ChainPoint.liftDiscHom o g hp n) :=
  (ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint (ChainNode.lift_monotone o h))
    (ChainPoint.liftDiscHom o g hp n')
    (ChainNode.discHom A.disjoint (ChainNode.lift_monotone o h) ≫
      ChainPoint.liftDiscHom o g hp n') rfl).trans
    (ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom o g hp n)
      (ChainNode.discHom B.disjoint h) _
      ((Category.comp_id g).trans (Category.id_comp g).symm)).symm

/-- There is a fitting map at every node that a node restricts to. -/
private theorem exists_fits {N n : ChainNode B.operation} (h : N ≤ n)
    (θ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N))
      (B.torsor N) (A.torsor (N.lift o))) :
    ∃ φ, Fits (hp := hp) h θ φ :=
  ⟨(A.restrict (ChainNode.lift_monotone o h)).lift ((B.restrict h).comp θ) _
      (functionsTestHom_lift_square h),
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩

/-- Fitting maps are unique. -/
private theorem eq_of_fits {N n : ChainNode B.operation} {h : N ≤ n}
    {θ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N))
      (B.torsor N) (A.torsor (N.lift o))}
    {φ φ' : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp n))
      (B.torsor n) (A.torsor (n.lift o))} (e : Fits h θ φ) (e' : Fits h θ φ') : φ = φ' :=
  (A.restrict (ChainNode.lift_monotone o h)).hom_ext_of_comp (e.trans e'.symm)

/-- A map fits through an intermediate node. -/
private theorem Fits.trans {N n n' : ChainNode B.operation} {h : N ≤ n} {h' : n ≤ n'}
    {θ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N))
      (B.torsor N) (A.torsor (N.lift o))}
    {φ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp n))
      (B.torsor n) (A.torsor (n.lift o))}
    {φ' : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp n'))
      (B.torsor n') (A.torsor (n'.lift o))}
    (e : Fits h θ φ) (e' : Fits h' φ φ') : Fits (h.trans h') θ φ' := by
  calc φ'.hom ≫ (A.restrict _).hom
      = (φ'.hom ≫ (A.restrict (ChainNode.lift_monotone o h')).hom) ≫
          (A.restrict (ChainNode.lift_monotone o h)).hom :=
        (ChainPoint.comp_restrict _ _ _).symm
    _ = (B.restrict h').hom ≫ (B.restrict h).hom ≫ θ.hom := by
        rw [show φ'.hom ≫ _ = _ from e', Category.assoc, show φ.hom ≫ _ = _ from e]
    _ = _ := by rw [← Category.assoc, B.restrict_trans]

/-- **A morphism of chains from maps at two nodes** and at a node to which both restrict, when
every node restricts from one of the two, and from the third if from both. -/
theorem exists_chainHom_of_nodes {N₀ N₁ N : ChainNode B.operation} (h₀ : N₀ ≤ N) (h₁ : N₁ ≤ N)
    (hcover : ∀ n, N₀ ≤ n ∨ N₁ ≤ n) (hboth : ∀ n, N₀ ≤ n → N₁ ≤ n → N ≤ n)
    (θ₀ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₀))
      (B.torsor N₀) (A.torsor (N₀.lift o)))
    (θ₁ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₁))
      (B.torsor N₁) (A.torsor (N₁.lift o)))
    (θ : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp N))
      (B.torsor N) (A.torsor (N.lift o)))
    (e₀ : θ.hom ≫ (A.restrict (ChainNode.lift_monotone o h₀)).hom = (B.restrict h₀).hom ≫ θ₀.hom)
    (e₁ : θ.hom ≫ (A.restrict (ChainNode.lift_monotone o h₁)).hom =
      (B.restrict h₁).hom ≫ θ₁.hom) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ ∃ e : f.operation = o,
      (f.torsor N₀).hom ≫
          (A.restrict (congrArg (ChainNode.lift · N₀) e.symm).le).hom = θ₀.hom ∧
        (f.torsor N₁).hom ≫
          (A.restrict (congrArg (ChainNode.lift · N₁) e.symm).le).hom = θ₁.hom := by
  classical
  have key : ∀ n, ∃ φ, (∀ h : N₀ ≤ n, Fits (hp := hp) h θ₀ φ) ∧
      ∀ h : N₁ ≤ n, Fits (hp := hp) h θ₁ φ := by
    intro n
    by_cases hn : N₀ ≤ n ∧ N₁ ≤ n
    · obtain ⟨φ, hφ⟩ := exists_fits (hboth n hn.1 hn.2) θ
      exact ⟨φ, fun _ => Fits.trans e₀ hφ, fun _ => Fits.trans e₁ hφ⟩
    · rcases hcover n with h | h
      · obtain ⟨φ, hφ⟩ := exists_fits h θ₀
        exact ⟨φ, fun _ => hφ, fun h' => absurd ⟨h, h'⟩ hn⟩
      · obtain ⟨φ, hφ⟩ := exists_fits h θ₁
        exact ⟨φ, fun h' => absurd ⟨h', h⟩ hn, fun _ => hφ⟩
  choose φ hφ₀ hφ₁ using key
  have hnat : ∀ {n n' : ChainNode B.operation} (h : n ≤ n'), Fits h (φ n) (φ n') := by
    intro n n' h
    obtain ⟨ψ, hψ⟩ := exists_fits h (φ n)
    have e : ψ = φ n' := by
      rcases hcover n with h' | h'
      · exact eq_of_fits ((hφ₀ n h').trans hψ) (hφ₀ n' (h'.trans h))
      · exact eq_of_fits ((hφ₁ n h').trans hψ) (hφ₁ n' (h'.trans h))
    exact e ▸ hψ
  have hself : ∀ (M : ChainNode B.operation) {θ' φ'}, Fits (hp := hp) (le_refl M) θ' φ' →
      φ'.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_refl M))).hom = θ'.hom := fun M _ _ e => by
    refine Eq.trans e ?_
    rw [show (B.restrict (le_refl M)).hom = 𝟙 _ from B.restrict_refl M, Category.id_comp]
  exact ⟨⟨o, g, hp, φ, fun h => (hnat h).symm⟩, rfl, rfl, hself N₀ (hφ₀ N₀ le_rfl),
    hself N₁ (hφ₁ N₁ le_rfl)⟩

end LanglandsTheory

end
