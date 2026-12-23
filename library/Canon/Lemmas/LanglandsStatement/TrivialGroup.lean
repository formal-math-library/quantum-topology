import Canon.LanglandsStatement.Satake.SchubertVariety
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# The trivial group in the lattice models

The trivial group with itself as Borel subgroup and torus, its realisation by the trivial
line and its realisation by no representation at all.  The Schubert varieties are the closure of
one point, while the lattice ambient of level one of the first realisation falls into three open
parts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement.TrivialGroup

variable (k : Type u) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem smoothConnected_bot :
    HopfAlgebra.IsOppositeBorelPair.IsSmoothConnected k (⊥ : Ideal k) := by
  have : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
  refine ⟨?_, Algebra.Smooth.of_equiv (AlgEquiv.quotientBot k k).symm, ?_⟩
  · have : (Submodule.restrictScalars k (⊥ : Ideal k)).IsCoideal :=
      ⟨fun x hx => by rw [show x = 0 from hx, map_zero],
        fun x hx => by rw [show x = 0 from hx, map_zero, map_zero]⟩
    exact ⟨fun x hx => by rw [Ideal.mem_bot.1 hx, map_zero]; exact Ideal.zero_mem _⟩
  · have : IsDomain (k ⧸ (⊥ : Ideal k)) :=
      (Ideal.Quotient.isDomain_iff_prime _).2 Ideal.isPrime_bot
    infer_instance

/-- The trivial group with itself as Borel subgroup and torus. -/
def borelTorus : HopfAlgebra.BorelTorus k k PUnit.{u+1} where
  borel := ⊥
  torus := Bialgebra.unitBialgHom k _
  radical := ⊥
  torus_surjective := fun f => ⟨f.coeff PUnit.unit, by
    ext
    simp [Bialgebra.unitBialgHom]⟩
  borel_le_ker_torus := bot_le
  isBorel := ⟨⟨smoothConnected_bot k, inferInstance⟩, fun J _ _ => bot_le⟩
  isMaximalTorus := by
    have h : RingHom.ker ((Bialgebra.unitBialgHom k (AddMonoidAlgebra k PUnit.{u+1}) :
        k →ₐ[k] AddMonoidAlgebra k PUnit.{u+1})) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective _)
    rw [h]
    refine ⟨⟨smoothConnected_bot k, (smoothConnected_bot k).1, ?_⟩, fun J _ _ => bot_le⟩
    have := (smoothConnected_bot k).1
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show (Ideal.Quotient.mk ⊥ c : k ⧸ (⊥ : Ideal k)) = c • (1 : _) by
      rw [Algebra.smul_def, mul_one]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (show IsGroupLikeElem k (1 : k ⧸ (⊥ : Ideal k)) from IsGroupLikeElem.one))
  isUnipotentRadical := ⟨⟨le_rfl, smoothConnected_bot k,
      fun R _ _ g h _ _ a ha => by rw [Ideal.mem_bot.1 ha, map_zero],
      fun h _ b => ⟨1, by
        obtain rfl : h = AlgHom.id k k := Subsingleton.elim _ _
        simp [HopfAlgebra.rightTranslation]⟩⟩, fun J _ => bot_le⟩


/-- The realisation of the trivial group by the trivial line. -/
abbrev realisation : MatrixRealisation k k :=
  ⟨1, fun _ => 1, fun _ _ _ => 1,
    fun _ => ⟨fun i j => by simp, fun i j => by simp [Subsingleton.elim i j]⟩,
    Subsingleton.elim _ _⟩

/-- The realisation of the trivial group by the empty family, whose ambients are points. -/
abbrev emptyRealisation : MatrixRealisation k k :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, Subsingleton.elim _ _⟩

/-- The part of the ambient of level one where the subspace has a given dimension. -/
def dimensionPart (d : Fin (Fintype.card ((realisation k).Slots 0 1) + 1)) :
    ((realisation k).latticeAmbient 1 k).left.Opens :=
  (Pi.π (fun j => latticeFactor k ((realisation k).Slots j 1)) (0 : Fin 1)).left ⁻¹ᵁ
    (Sigma.ι (fun d : Fin (Fintype.card ((realisation k).Slots 0 1) + 1) =>
      (grassmannianScheme k ((realisation k).Slots 0 1) d).left) d).opensRange

theorem dimensionPart_nonempty (W : Submodule k ((realisation k).Slots 0 1 → k))
    (h : Module.finrank k W < Fintype.card ((realisation k).Slots 0 1) + 1) :
    ∃ x, x ∈ dimensionPart k ⟨_, h⟩ := by
  let W' : ∀ j : Fin (realisation k).count, Submodule k ((realisation k).Slots j 1 → k) :=
    fun j => (Subsingleton.elim (0 : Fin 1) j) ▸ W
  have h' : ∀ j : Fin (realisation k).count,
      Module.finrank k (W' j) < Fintype.card ((realisation k).Slots j 1) + 1 := by
    intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact h
  let p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      (realisation k).latticeAmbient 1 k :=
    Pi.lift fun j => MatrixRealisation.subspacePoint (W' j) (h' j)
  let x : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  refine ⟨p.left.base x, ?_⟩
  have hp : p.left ≫ (Pi.π (fun j => latticeFactor k ((realisation k).Slots j 1)) (0 : Fin 1)).left =
      (MatrixRealisation.subspacePoint (k := k) (W' 0) (h' 0)).left :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left
      (Pi.lift_π (fun j => MatrixRealisation.subspacePoint (k := k) (W' j) (h' j)) (0 : Fin 1)))
  have he := congrArg (fun q : Spec (CommRingCat.of k) ⟶
    (latticeFactor k ((realisation k).Slots 0 1)).left => q.base x) hp
  have hm : (MatrixRealisation.subspacePoint (k := k) (W' 0) (h' 0)).left.base x ∈
      (Sigma.ι (fun d : Fin (Fintype.card ((realisation k).Slots 0 1) + 1) =>
        (grassmannianScheme k ((realisation k).Slots 0 1) d).left) ⟨_, h⟩).opensRange :=
    ⟨_, rfl⟩
  let O := (Sigma.ι (fun d : Fin (Fintype.card ((realisation k).Slots 0 1) + 1) =>
    (grassmannianScheme k ((realisation k).Slots 0 1) d).left) ⟨_, h⟩).opensRange
  change (Pi.π (fun j => latticeFactor k ((realisation k).Slots j 1)) (0 : Fin 1)).left.base
    (p.left.base x) ∈ O
  exact Eq.mpr (congrArg (fun y => y ∈ O) ((Scheme.Hom.comp_apply _ _ x).symm.trans he)) hm

omit [IsAlgClosed k] in
theorem disjoint_dimensionPart {d d' : Fin (Fintype.card ((realisation k).Slots 0 1) + 1)}
    (h : d ≠ d') : Disjoint (dimensionPart k d : Set ((realisation k).latticeAmbient 1 k).left)
      (dimensionPart k d') :=
  Set.disjoint_left.2 fun _ hx hx' => Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2
    (disjoint_opensRange_sigmaι (fun d : Fin (Fintype.card ((realisation k).Slots 0 1) + 1) =>
      (grassmannianScheme k ((realisation k).Slots 0 1) d).left) d d' h)) hx hx'

/-- Finitely many Schubert varieties of the trivial group leave a non-empty open part of the
ambient of level one. -/
theorem exists_open_disjoint (S : Finset (PUnit.{u + 1} →+ ℤ)) :
    ∃ V : ((realisation k).latticeAmbient 1 k).left.Opens, V ≠ ⊥ ∧
      Disjoint (V : Set ((realisation k).latticeAmbient 1 k).left)
        (⋃ l ∈ S, (realisation k).schubertVariety (borelTorus k) 1 l) := by
  have hsub : Subsingleton (LoopGroup k k k) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  have h0 : Module.finrank k (⊥ : Submodule k ((realisation k).Slots 0 1 → k)) <
      Fintype.card ((realisation k).Slots 0 1) + 1 := by simp
  have h1 : Module.finrank k (⊤ : Submodule k ((realisation k).Slots 0 1 → k)) <
      Fintype.card ((realisation k).Slots 0 1) + 1 := by simp
  have hne : (⟨_, h0⟩ : Fin (Fintype.card ((realisation k).Slots 0 1) + 1)) ≠ ⟨_, h1⟩ := by
    simp [Fin.ext_iff, realisation]
  have key : ∀ d, (realisation k).loopClosedPoint 1 1 ∉ dimensionPart k d →
      Disjoint (dimensionPart k d : Set ((realisation k).latticeAmbient 1 k).left)
        (⋃ l ∈ S, (realisation k).schubertVariety (borelTorus k) 1 l) := by
    intro d hd
    rw [Set.disjoint_iUnion₂_right]
    intro l _
    refine Disjoint.closure_right ?_ (dimensionPart k d).isOpen
    refine Set.disjoint_left.2 fun x hx ⟨g, _, hg⟩ => hd ?_
    rw [Subsingleton.elim g 1] at hg
    exact hg ▸ hx
  by_cases hx : (realisation k).loopClosedPoint 1 1 ∈ dimensionPart k ⟨_, h0⟩
  · obtain ⟨y, hy⟩ := dimensionPart_nonempty k _ h1
    refine ⟨_, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨y, hy⟩, key _ fun h => ?_⟩
    exact Set.disjoint_left.1 (disjoint_dimensionPart k hne) hx h
  · obtain ⟨y, hy⟩ := dimensionPart_nonempty k _ h0
    exact ⟨_, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨y, hy⟩, key _ hx⟩

end LanglandsStatement.TrivialGroup

end
