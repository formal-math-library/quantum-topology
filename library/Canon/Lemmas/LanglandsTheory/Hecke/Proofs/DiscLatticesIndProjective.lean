import Canon.Lemmas.LanglandsTheory.FibreStages.CoordinateStages
import Canon.Lemmas.LanglandsTheory.Hecke.CoordinateBlocks
import Canon.Lemmas.LanglandsTheory.Hecke.DiscLatticeClosed
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Families of lattices on a disc form an ind-projective space

For a group with a faithful representation and a normalised integral, the finite families of
lattices in an affine torsor on the punctured disc of an `R`-point of `X^I` that satisfy finitely
many conditions of containment are ind-projective over `Spec R`.  These are the stages of the
chains of modifications of a bundle on a disc.

## Main results

* `LanglandsTheory.Hecke.LatticeConditions.exists_isIndPresentation_familiesPoints`: the bounded
  families;
* `LanglandsTheory.Hecke.LatticeConditions.isIndProjectiveOnAlgebras_familiesPoints`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry
open HopfAlgebra RightComodule ClassicalLanglands BeilinsonDrinfeldGrassmannian
open Grassmannian (extendSubmodule)

namespace LanglandsTheory.Hecke

attribute [local instance] rowsParamModule rowsParamModule_tower

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {T : AffineTorsor k H (discRing x)} {n : ℕ} {c : Fin n → Fin n → H}
  {ι : Type u} [Fintype ι] {w : ι → T.rows c}
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

/-- The quotient by the coordinates of a bounded lattice is projective. -/
theorem IsBoundedBy.projective_quotient (hc : FDComod.IsComatrix (k := k) c) {m : ℕ}
    (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
      discKer x 0 ^ (2 * m) • (⊤ : Submodule (discRing x) (T.rows c)))
    {f : R →ₐ[k] A} {Λ : Submodule (discRing (paramTuple x f)) (DiskRows n T f)}
    (h : IsBoundedBy c m Λ) : Module.Projective A ((ι → A) ⧸ boundedCoords w m Λ) :=
  h.isModificationCoords.projective_quotient (isBandIdeal_discKer _) hc
    (exists_sub_diskFrame_mem hc hw f)

/-- A natural isomorphism carries the image of the preimage of a point to the image of the
point. -/
theorem app_map_inv_app {C : Type*} [Category C] {F G : C ⥤ Type u} (e : F ≅ G) {A B : C}
    (g : A ⟶ B) (y : G.obj A) : e.hom.app B (F.map g (e.inv.app A y)) = G.map g y := by
  rw [NatTrans.naturality_apply, e.inv_hom_id_app_apply]

namespace LatticeConditions

variable {J E : Type u} [Fintype J] [DecidableEq J] (D : LatticeConditions T c J E)

/-- The bounded families with their coordinates. -/
def HasCoords (w : ι → T.rows c) (M : ℕ) {A : Type u} [CommRing A] [Algebra k A] (a : D.Family A)
    (N : Submodule A (J × ι → A)) : Prop :=
  (∀ j, IsBoundedBy c M (a.lattice j)) ∧
    (∀ q, (D.ideal q).map (toDisc a.map) ^ M • D.member a.map a.lattice (D.lhs q) ≤
      D.member a.map a.lattice (D.rhs q)) ∧
    N = blockSubmodule fun j => boundedCoords w M (a.lattice j)

variable {D}

omit [Fintype J] [DecidableEq J] in
/-- Bounded lattices that satisfy the bounded conditions form a family with their coordinates. -/
theorem exists_hasCoords {w : ι → T.rows c} {M : ℕ} {f : R →ₐ[k] A}
    {L : J → Submodule (discRing (paramTuple x f)) (DiskRows n T f)}
    (hb : ∀ j, IsBoundedBy c M (L j))
    (hq : ∀ q, (D.ideal q).map (toDisc f) ^ M • D.member f L (D.lhs q) ≤ D.member f L (D.rhs q))
    {N : Submodule A (J × ι → A)}
    (hN : N = blockSubmodule fun j => boundedCoords w M (L j)) :
    ∃ a : D.Family A, a.map = f ∧ D.HasCoords w M a N :=
  ⟨⟨f, L, fun j => (hb j).1, fun q => ⟨M, hq q⟩⟩, rfl, hb, hq, hN⟩

variable {M : ℕ} (hc : FDComod.IsComatrix (k := k) c)
  (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
    discKer x 0 ^ (2 * M) • (⊤ : Submodule (discRing x) (T.rows c)))

include hw in
omit [DecidableEq J] in
/-- Coordinates of families extend along maps of algebras. -/
theorem HasCoords.map {a : D.Family A} {N : Submodule A (J × ι → A)} (h : D.HasCoords w M a N)
    (g : A →ₐ[k] B) :
    letI := g.toRingHom.toAlgebra
    D.HasCoords w M (a.push hc g) (extendSubmodule B N) := by
  classical
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.commutes r).symm
  have hg : IsScalarTower.toAlgHom k A B = g := AlgHom.ext fun _ => rfl
  obtain ⟨hb, hq, rfl⟩ := h
  have key : ∀ j, IsBoundedBy c M (pushLattice T (rfl : g.comp a.map = _) (a.lattice j)) ∧
      boundedCoords w M (pushLattice T (rfl : g.comp a.map = _) (a.lattice j)) =
        extendSubmodule B (boundedCoords w M (a.lattice j)) := fun j => by
    have := (hb j).push hc (f' := g.comp a.map) (by rw [hg]) hw
    simp only [hg] at this
    exact this
  refine ⟨fun j => (key j).1, fun q => ?_, ?_⟩
  · have h' := pushLattice_mono (rfl : g.comp a.map = _) (hq q)
    rw [pushLattice_smul, Ideal.map_pow] at h'
    show (D.ideal q).map (toDisc (g.comp a.map)) ^ M •
        D.member (g.comp a.map) (fun j => pushLattice T rfl (a.lattice j)) (D.lhs q) ≤
      D.member (g.comp a.map) (fun j => pushLattice T rfl (a.lattice j)) (D.rhs q)
    rw [D.member_push, D.member_push, ← toDisc_comp (x := x) (rfl : g.comp a.map = _),
      ← Ideal.map_mapₐ]
    exact h'
  · rw [extendSubmodule_blockSubmodule]
    exact congrArg blockSubmodule (funext fun j => (key j).2.symm)

variable (hfixed : ∀ e, IsBoundedBy c M (D.fixed e))

include hc hw hfixed in
omit [Fintype J] [DecidableEq J] in
/-- The members of a bounded family are bounded. -/
theorem isBoundedBy_member {f : R →ₐ[k] A}
    {L : J → Submodule (discRing (paramTuple x f)) (DiskRows n T f)}
    (hL : ∀ j, IsBoundedBy c M (L j)) : ∀ a, IsBoundedBy c M (D.member f L a) := by
  rintro (j | e)
  · exact hL j
  · let _ := f.toRingHom.toAlgebra
    have : IsScalarTower k R A := .of_algebraMap_eq fun r => (f.commutes r).symm
    have hg : IsScalarTower.toAlgHom k R A = f := AlgHom.ext fun _ => rfl
    have := ((hfixed e).push hc (f' := f) (by rw [hg, AlgHom.comp_id]) hw).1
    simp only [hg] at this
    exact this

variable (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

include hc hw hfixed in
omit [Fintype J] [DecidableEq J] in
/-- One condition on given lattices is closed on the parameters. -/
theorem isClosedCondition_cond {f : R →ₐ[k] A}
    {L : J → Submodule (discRing (paramTuple x f)) (DiskRows n T f)}
    (hL : ∀ j, IsBoundedBy c M (L j)) (q : D.Cond) :
    IsClosedCondition (k := k) (A := A) fun _ _ _ g =>
      (D.ideal q).map (toDisc (g.comp f)) ^ M •
          D.member (g.comp f) (fun j => pushLattice T rfl (L j)) (D.lhs q) ≤
        D.member (g.comp f) (fun j => pushLattice T rfl (L j)) (D.rhs q) := by
  have ha := isBoundedBy_member hc hw hfixed hL (D.lhs q)
  have hb := isBoundedBy_member hc hw hfixed hL (D.rhs q)
  have := hb.projective_quotient hc hw
  obtain ⟨𝔞, h⟩ := exists_ideal_pushLattice_le hc hw hb
    (P := discKer (paramTuple x f) 0 ^ M • ((D.ideal q).map (toDisc f) ^ M •
      D.member f L (D.lhs q)))
    ((Submodule.smul_mono le_rfl Submodule.smul_le_right).trans ha.2.1)
  refine ⟨𝔞, fun B _ _ g => ?_⟩
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.commutes r).symm
  have hg : IsScalarTower.toAlgHom k A B = g := AlgHom.ext fun _ => rfl
  have h' := h B (g.comp f) (by rw [hg])
  simp only [hg] at h'
  refine Iff.trans ?_ h'
  beta_reduce
  rw [D.member_push, D.member_push, pushLattice_smul, pushLattice_smul, pushLattice_smul]
  simp only [Ideal.map_pow, Ideal.map_mapₐ, toDisc_comp, map_discKer_discHom]
  exact ⟨fun hle => Submodule.smul_mono le_rfl hle,
    fun hle => (isBandIdeal_discKer _).le_of_smul_le_smul hle⟩

include hc hw in
omit [Fintype J] in
/-- Families over one point are determined by their coordinates. -/
theorem HasCoords.eq_of {a a' : D.Family A} {N : Submodule A (J × ι → A)}
    (h : D.HasCoords w M a N) (h' : D.HasCoords w M a' N) (e : a.map = a'.map) : a = a' := by
  obtain ⟨f, L, hL⟩ := a
  obtain ⟨f', L', hL'⟩ := a'
  obtain rfl : f = f' := e
  obtain rfl : L = L' := funext fun j => (h.1 j).eq_of_coords hc hw (h'.1 j) (by
    rw [← blockPart_blockSubmodule (fun j => boundedCoords w M (L j)) j,
      ← blockPart_blockSubmodule (fun j => boundedCoords w M (L' j)) j]
    exact congrArg (blockPart · j) (h.2.2.symm.trans h'.2.2))
  rfl

include hc hw hfixed htop hμ in
/-- **Coordinates of families over a point form a closed condition.** -/
theorem isClosedCondition_hasCoords (f : R →ₐ[k] A) (N : Submodule A (J × ι → A))
    [Module.Projective A ((J × ι → A) ⧸ N)] :
    IsClosedCondition (k := k) (A := A) fun B _ _ g => ∃ a : D.Family B, a.map = g.comp f ∧
      D.HasCoords w M a (letI := g.toRingHom.toAlgebra; extendSubmodule B N) := by
  obtain ⟨𝔞₁, h₁⟩ := exists_ideal_eq_blockSubmodule N
  refine IsClosedCondition.inf_of_quotient (𝔞 := 𝔞₁) (fun B _ _ g ⟨a, _, ha⟩ => ?_) ?_
  · let _ := g.toRingHom.toAlgebra
    exact (h₁ B).1 ⟨_, ha.2.2⟩
  -- the parts over the first closed part
  obtain ⟨N₁, hN₁⟩ := (h₁ (A ⧸ 𝔞₁)).2 (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  let f₁ : R →ₐ[k] A ⧸ 𝔞₁ := (Ideal.Quotient.mkₐ k 𝔞₁).comp f
  have hproj : ∀ j, Module.Projective (A ⧸ 𝔞₁) ((ι → A ⧸ 𝔞₁) ⧸ N₁ j) :=
    projective_quotient_of_blockSubmodule N₁
      (hN₁ ▸ Grassmannian.projective_quotient_extendSubmodule N _)
  have h₂ : ∀ j, IsClosedCondition (k := k) (A := A ⧸ 𝔞₁) fun B _ _ g =>
      ∃ Λ : Submodule (discRing (paramTuple x (g.comp f₁))) (DiskRows n T (g.comp f₁)),
        IsBoundedBy c M Λ ∧ boundedCoords w M Λ =
          (letI := g.toRingHom.toAlgebra; extendSubmodule B (N₁ j)) := fun j => by
    have := hproj j
    obtain ⟨𝔟, h⟩ := exists_ideal_boundedCoords hc hw htop hμ f₁ (N₁ j)
    refine ⟨𝔟, fun B _ _ g => ?_⟩
    let _ := g.toRingHom.toAlgebra
    have : IsScalarTower k (A ⧸ 𝔞₁) B := .of_algebraMap_eq fun r => (g.commutes r).symm
    exact h B (g.comp f₁) rfl
  obtain ⟨𝔞₂, h₂'⟩ := isClosedCondition_forall h₂
  refine IsClosedCondition.inf_of_quotient (𝔞 := 𝔞₂) (fun B _ _ g => ?_) ?_
  · rintro ⟨⟨f', L, hL⟩, hf', ha⟩
    refine (h₂' B g).1 fun j => ?_
    obtain rfl : f' = g.comp f₁ := hf'
    refine ⟨L j, ha.1 j, ?_⟩
    let _ := g.toRingHom.toAlgebra
    let _ := (g.comp (Ideal.Quotient.mkₐ k 𝔞₁)).toRingHom.toAlgebra
    have : IsScalarTower A (A ⧸ 𝔞₁) B := .of_algebraMap_eq fun _ => rfl
    have e : extendSubmodule B N = blockSubmodule fun j => extendSubmodule B (N₁ j) := by
      rw [← extendSubmodule_blockSubmodule, ← hN₁,
        Grassmannian.extendSubmodule_extendSubmodule]
    rw [← blockPart_blockSubmodule (fun j => boundedCoords w M (L j)) j,
      ← blockPart_blockSubmodule (fun j => extendSubmodule B (N₁ j)) j, ← e]
    exact congrArg (blockPart · j) ha.2.2.symm
  -- the lattices over the second closed part
  let q₂ := Ideal.Quotient.mkₐ k 𝔞₂
  choose L hLb hLN using (h₂' ((A ⧸ 𝔞₁) ⧸ 𝔞₂) q₂).2 (le_of_eq (Ideal.mk_ker).symm)
  refine IsClosedCondition.congr
    (isClosedCondition_forall fun q => isClosedCondition_cond hc hw hfixed hLb q)
    fun B _ _ g => ?_
  let _ := g.toRingHom.toAlgebra
  let _ := ((g.comp q₂).comp (Ideal.Quotient.mkₐ k 𝔞₁)).toRingHom.toAlgebra
  let _ := (g.comp q₂).toRingHom.toAlgebra
  let _ := q₂.toRingHom.toAlgebra
  have : IsScalarTower k ((A ⧸ 𝔞₁) ⧸ 𝔞₂) B := .of_algebraMap_eq fun r => (g.commutes r).symm
  have : IsScalarTower A (A ⧸ 𝔞₁) B := .of_algebraMap_eq fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A ⧸ 𝔞₁) (S := (A ⧸ 𝔞₁) ⧸ 𝔞₂) (A := B)
    fun _ => rfl
  have hg : IsScalarTower.toAlgHom k ((A ⧸ 𝔞₁) ⧸ 𝔞₂) B = g := AlgHom.ext fun _ => rfl
  have key : ∀ j, IsBoundedBy c M (pushLattice T (rfl : g.comp (q₂.comp f₁) = _) (L j)) ∧
      boundedCoords w M (pushLattice T (rfl : g.comp (q₂.comp f₁) = _) (L j)) =
        extendSubmodule B (N₁ j) := fun j => by
    have := (hLb j).push hc (f' := g.comp (q₂.comp f₁)) (by rw [hg]) hw
    simp only [hg] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hLN]
    exact Grassmannian.extendSubmodule_extendSubmodule (A := A ⧸ 𝔞₁) B (N₁ j)
  have e : extendSubmodule B N = blockSubmodule fun j => extendSubmodule B (N₁ j) := by
    rw [← extendSubmodule_blockSubmodule, ← hN₁, Grassmannian.extendSubmodule_extendSubmodule]
  constructor
  · intro hq
    exact exists_hasCoords (D := D) (f := g.comp (q₂.comp f₁))
      (L := fun j => pushLattice T rfl (L j)) (fun j => (key j).1) hq
      (e.trans (congrArg blockSubmodule (funext fun j => (key j).2.symm)))
  · rintro ⟨⟨f', L', hL'⟩, hf', hb, hcond, hN⟩
    obtain rfl : f' = g.comp (q₂.comp f₁) := hf'
    have hLL : L' = fun j => pushLattice T rfl (L j) := funext fun j =>
      (hb j).eq_of_coords hc hw (key j).1 (by
        rw [(key j).2, ← blockPart_blockSubmodule (fun j => boundedCoords w M (L' j)) j,
          ← blockPart_blockSubmodule (fun j => extendSubmodule B (N₁ j)) j, ← e]
        exact congrArg (blockPart · j) hN.symm)
    subst hLL
    exact hcond

variable (D)

/-- The parameters of a family, as a point of the spectrum. -/
def familiesPoints (hc : FDComod.IsComatrix (k := k) c) :
    D.families hc ⋙ uliftFunctor.{u + 1} ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))) ⋙ uliftFunctor.{u + 1} :=
  Functor.whiskerRight
    (D.familiesProj hc ≫ (LanglandsSpectral.coyonedaIsoSchemePoints (CommAlgCat.of k R)).hom) _

include htop hμ in
/-- **Families of lattices on a disc that satisfy finitely many conditions are presented by a
sequence of schemes projective over the parameters**, the bounded families. -/
theorem exists_isIndPresentation_familiesPoints [Finite E] [Finite D.Cond] :
    ∃ (Z : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k)))
      (κ : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj j) ⋙ uliftFunctor.{u + 1} ⟶
        D.families hc ⋙ uliftFunctor.{u + 1}),
      IsIndPresentation Z κ ∧ ∀ j, ∃ q : Z.obj j ⟶
          (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)), IsProjectiveOver q ∧
        Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map q)
          uliftFunctor.{u + 1} = κ j ≫ D.familiesPoints hc := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite D.Cond
  have := T.isTorsor.projective_equivariantRows hc
  have := T.isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing x) (T.rows c) := ‹_›
  have : Module.Finite (discRing x) (T.rows c) := ‹_›
  choose m₀ hm₀ using fun e => exists_isBoundedBy hc (D.isDiskLattice_fixed e)
  let b : ℕ → ℕ := fun m => m + Finset.univ.sup m₀
  have hfix : ∀ m e, IsBoundedBy c (b m) (D.fixed e) := fun m e =>
    (hm₀ e).mono ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.le_add_left _ _))
  choose ι' hι' z hz using fun m : ℕ =>
    (isBandIdeal_discKer x).exists_spanning (E := T.rows c) (2 * b m)
  let iso := LanglandsSpectral.coyonedaIsoSchemePoints (CommAlgCat.of k R)
  refine FibreStages.exists_isIndPresentation_of_coordinates (D.familiesPoints hc)
    (fun m => J × ι' m)
    (fun m A a N => D.HasCoords (z m) (b m) a.down N) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m A B g a N h
    exact h.map hc (hz m) g.hom
  · rintro m A a N ⟨hb, -, rfl⟩
    exact projective_quotient_blockSubmodule _ fun j => (hb j).projective_quotient hc (hz m)
  · intro m A y N hN
    obtain ⟨𝔞, h⟩ := isClosedCondition_hasCoords (D := D) hc (hz m) (hfix m) htop hμ
      (iso.inv.app A y).hom N
    refine ⟨𝔞, fun B g => Iff.trans ?_ (h B g.hom)⟩
    have hy : iso.hom.app B (CommAlgCat.ofHom (g.hom.comp (iso.inv.app A y).hom)) =
        ((Scheme.schemePoints (CommRingCat.of k)).obj _).map g y :=
      app_map_inv_app iso g y
    constructor
    · rintro ⟨a, ha, ha'⟩
      refine ⟨a.down, congrArg CommAlgCat.Hom.hom
        ((iso.app B).toEquiv.injective (ha.trans hy.symm) :
          CommAlgCat.ofHom a.down.map = _), ha'⟩
    · rintro ⟨a, ha, ha'⟩
      exact ⟨⟨a⟩, (congrArg (fun f => iso.hom.app B (CommAlgCat.ofHom f)) ha).trans hy, ha'⟩
  · rintro m A ⟨a⟩ ⟨a'⟩ N h h' hp
    refine congrArg ULift.up (h.eq_of hc (hz m) h' (congrArg CommAlgCat.Hom.hom
      ((iso.app A).toEquiv.injective (congrArg ULift.down hp) :
        CommAlgCat.ofHom a.map = CommAlgCat.ofHom a'.map)))
  · rintro m A a N N' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩
    rfl
  · rintro m m' A a N hm ⟨hb, hq, -⟩
    have hbm : b m ≤ b m' := Nat.add_le_add_right hm _
    exact ⟨_, fun j => (hb j).mono hbm, fun q =>
      (Submodule.smul_mono (Ideal.pow_le_pow_right hbm) le_rfl).trans (hq q), rfl⟩
  · rintro A ⟨a⟩
    choose mj hmj using fun j => exists_isBoundedBy hc (a.satisfies.1 j)
    choose p hp using a.satisfies.2
    let m := Finset.univ.sup mj ⊔ Finset.univ.sup p
    have hle : m ≤ b m := Nat.le_add_right _ _
    refine ⟨m, _, fun j => (hmj j).mono (le_trans ?_ hle), fun q =>
      (Submodule.smul_mono (Ideal.pow_le_pow_right (le_trans ?_ hle)) le_rfl).trans (hp q), rfl⟩
    · exact (Finset.le_sup (Finset.mem_univ j)).trans le_sup_left
    · exact (Finset.le_sup (Finset.mem_univ q)).trans le_sup_right

include htop hμ in
/-- **Families of lattices on a disc that satisfy finitely many conditions are ind-projective over
the parameters.** -/
theorem isIndProjectiveOnAlgebras_familiesPoints [Finite E] [Finite D.Cond] :
    IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k)
      (F := D.families hc ⋙ uliftFunctor.{u + 1}) (D.familiesPoints hc) :=
  ⟨ULift.{u} ℕ, inferInstance, inferInstance,
    D.exists_isIndPresentation_familiesPoints hc htop hμ⟩

end LatticeConditions

end LanglandsTheory.Hecke
