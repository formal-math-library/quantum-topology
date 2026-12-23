/-
Lifting simplices from the braided autoequivalences to the Picard 2-group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorCochain
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorExtension
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorFrame
import Canon.Lemmas.TensorCat.Picard.Nerve.FromSubcomplex

/-!
# The projection `BPic(C) → BAut^br(C)` lifts against boundaries

* `FurtherTheory.FourthInvariant.projectionMap hC`: the projection as a map of simplicial sets.
* `FurtherTheory.FourthInvariant.surjective_projection`: every simplex of `BAut^br(C)` is hit.
* `FurtherTheory.FourthInvariant.hasLiftingProperty_projectionMap`: it lifts against the boundary
  of every simplex except in dimension four, so `BAut^br(C)` is the 2-truncation of `BPic(C)`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory Simplicial Opposite

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]
  {hC : HasTrivialMugerCenter C.carrier} {ι : Type} [Preorder ι]

variable (hC) in
/-- The projection `BPic(C) → BAut^br(C)` as a map of simplicial sets. -/
def projectionMap : (sectorClass hC).sSet ⟶
    SSet.uliftFunctor.{w + 2}.obj (classifyingSSet (BraidedAutGroupoid k C.carrier)) where
  app _ := ↾fun x => ULift.up (projection x)
  naturality _ _ _ := rfl

/-- The morphisms of the projection are those that the products carry. -/
theorem projection_eq_mk {x : BimodClass.SimplexFrame (sectorClass hC) ι}
    {y : (sectorClass hC).Simplex ι} (hy : y.toFrame = x)
    {T : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), (x.edge i j p).1 ⊗ (x.edge j l q).1 ⟶
      (x.edge i l (p.trans q)).1} {h h'}
    (hT : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), (sectors hC).Carries (x.triangle p q) (T p q)) :
    projection y = ⟨fun i j p => (x.edge i j p).1, T, h, h'⟩ := by
  subst hy
  refine (Simplex.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  funext i j l p q
  exact (((sectors hC).existsUnique_carries (y.triangle p q)).choose_spec.2 _ (hT p q)).symm

/-- Products of a frame with a given projection. -/
theorem isProduct_of_projection_eq {x : BimodClass.SimplexFrame (sectorClass hC) ι}
    {y : (sectorClass hC).Simplex ι} (hy : x = y.toFrame)
    {T : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), (x.edge i j p).1 ⊗ (x.edge j l q).1 ⟶
      (x.edge i l (p.trans q)).1} {h h'}
    (hb : projection y = ⟨fun i j p => (x.edge i j p).1, T, h, h'⟩) {i j l : ι} (p : i ≤ j)
    (q : j ≤ l) : (sectors hC).IsProduct (x.triangle p q) (T p q) := by
  subst hy
  obtain ⟨-, hT⟩ := (Simplex.mk.injEq ..).mp hb
  obtain rfl : _ = @T := eq_of_heq hT
  exact isProduct_triangle y p q

/-- **Simplices lift with given objects and products** on some tuples of vertices. -/
theorem exists_projection_frameExtends {n : ℕ}
    (Q : BimodClass.PartialSimplex (sectorClass hC) (Fin (n + 1)))
    (b : Simplex (BraidedAutGroupoid k C.carrier) (Fin (n + 1)))
    (hb : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : Q.Mem f),
      projection (Q.simplex f hf) = b.pullback f) :
    ∃ x : (sectorClass hC).Simplex (Fin (n + 1)), projection x = b ∧ Q.FrameExtends x.toFrame := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨S, -⟩ := AutSectors.exists_identifications hC
  obtain ⟨e, he, he'⟩ := Q.exists_edgesExtend fun i j p => S.sector (b.edge i j p)
  have h₁ : ∀ i j p, (e i j p).1 = b.edge i j p := fun i j p => by
    by_cases hm : Q.Mem (BimodClass.pairMap p)
    · have h := congrArg (fun y => y.edge 0 1 (by decide)) (hb _ hm)
      exact (congrArg Sigma.fst (he _ hm 0 1 (by decide))).symm.trans h
    · rw [he' i j p hm]
      rfl
  clear he'
  obtain ⟨edge, T, hT, hu⟩ := b
  obtain rfl : (fun i j p => (e i j p).1) = edge :=
    funext fun i => funext fun j => funext fun p => h₁ i j p
  obtain ⟨t, ht, ht'⟩ := Q.exists_frameExtends e he (fun p q c => (sectors hC).IsProduct c (T p q))
    fun p q _ => (sectors hC).exists_isProduct (T p q)
  have h₂ : ∀ {i j l : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l),
      (sectors hC).IsProduct (t p q) (T p q) := fun {i j l} p q => by
    by_cases hm : Q.Mem (BimodClass.tripleMap p q)
    · exact isProduct_of_projection_eq (ht _ hm) (hb _ hm) (i := 0) (j := 1) (l := 2) (by decide)
        (by decide)
    · exact ht' p q hm
  let X : BimodClass.PreSimplex (sectorClass hC) (Fin (n + 1)) := ⟨⟨e, t⟩, fun p q r =>
    ((sectors hC).nonempty_assocIso (h₂ p q) (h₂ _ r) (h₂ q r) (h₂ p _) (hT p q r)).some⟩
  exact ⟨(X.rescale (X.defect ⊥)).toSimplex (fun p q => (h₂ p q).1)
    (SharedLemmasB.NerveTruncation.defect_rescale_bot X), projection_eq_mk rfl fun p q => (h₂ p q).2,
    ht⟩

/-- **Every simplex of `BAut^br(C)` is a projection.** -/
theorem surjective_projection {n : ℕ} :
    Function.Surjective (projection : (sectorClass hC).Simplex (Fin (n + 1)) → _) := fun b => by
  obtain ⟨x, hx, -⟩ := exists_projection_frameExtends (hC := hC)
    ⟨fun _ => False, fun _ h => h, fun _ h => h.elim, fun _ h => h.elim⟩ b fun _ h => h.elim
  exact ⟨x, hx⟩

/-- The tuples of a boundary. -/
theorem mem_ofHom_boundary_iff {n m : ℕ} (g : (∂Δ[n] : SSet) ⟶ (sectorClass hC).sSet)
    (f : Fin (m + 1) →o Fin (n + 1)) :
    (BimodClass.PartialSimplex.ofHom g).Mem f ↔ ∃ j, ∀ s, f s ≠ j := by
  change SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋m⦌) f ∈ (SSet.boundary n).obj _ ↔ _
  rw [SSet.mem_boundary_iff_notMem_range]
  simp only [Set.mem_range, not_exists]
  rfl

/-- **Simplices lift with given boundary**, except in dimension four. -/
theorem exists_projection_boundary {n : ℕ} (hn : n ≠ 4)
    (g : (∂Δ[n] : SSet) ⟶ (sectorClass hC).sSet)
    (b : Simplex (BraidedAutGroupoid k C.carrier) (Fin (n + 1)))
    (hb : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
      (hf : (BimodClass.PartialSimplex.ofHom g).Mem f),
      projection ((BimodClass.PartialSimplex.ofHom g).simplex f hf) = b.pullback f) :
    ∃ x : (sectorClass hC).Simplex (Fin (n + 1)), projection x = b ∧
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (x : (sectorClass hC).sSet.obj (op ⦋n⦌)) = g := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  let Q := BimodClass.PartialSimplex.ofHom g
  obtain ⟨x, rfl, hx⟩ := exists_projection_frameExtends Q b hb
  rcases n.eq_zero_or_pos with rfl | hn'
  · refine ⟨x, rfl, BimodClass.PartialSimplex.ι_comp_symm_eq_of_extends g fun {m} f hf => ?_⟩
    obtain ⟨j, hj⟩ := (mem_ofHom_boundary_iff g f).1 hf
    exact absurd (Subsingleton.elim (α := Fin 1) _ _) (hj 0)
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨y, hy, hy'⟩ := Q.exists_preExtends x.toFrame hx fun p q r _ => ⟨x.tetrahedron p q r⟩
  obtain ⟨z, hz, hz'⟩ := BimodClass.PartialSimplex.exists_extends_of_defect
    (fun v => (mem_ofHom_boundary_iff g _).2 ((exists_ne v).imp fun _ h _ => h.symm)) hy'
    (hy ▸ fun p q => x.triangle_isComposite p q)
    fun {i j l m o} p q r s hm => absurd ((mem_ofHom_boundary_iff g _).2 (by
      by_contra! h
      have h₅ := Fintype.card_le_of_surjective _ h
      simp only [Fintype.card_fin] at h₅
      omega)) hm
  exact ⟨z, projection_eq_mk (hz'.trans hy) fun p q => (isProduct_triangle x p q).2,
    BimodClass.PartialSimplex.ι_comp_symm_eq_of_extends g hz⟩

variable (hC) in
/-- **The projection lifts against the boundary of every simplex** except in dimension four. -/
theorem hasLiftingProperty_projectionMap {n : ℕ} (hn : n ≠ 4) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet).Subcomplex).ι (projectionMap hC) where
  sq_hasLift {g b} sq := by
    obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
    obtain ⟨x, hx, hx'⟩ := exists_projection_boundary hn g b.down fun {m} f hf =>
      congrArg ULift.down (congrArg (fun φ => φ.app (op ⦋m⦌) ⟨SSet.stdSimplex.objMk f, hf⟩) sq.w)
    exact ⟨⟨⟨SSet.yonedaEquiv.symm x, hx',
      (SSet.yonedaEquiv_symm_comp (X := (sectorClass hC).sSet) x (projectionMap hC)).trans
        (congrArg _ (congrArg ULift.up hx))⟩⟩⟩

end FurtherTheory.FourthInvariant

end
