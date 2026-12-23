/-
Framed local systems and framed representations of the group of a punctured surface.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Surface
import Canon.Lemmas.FockGoncharov.ModuliStack.Conjugation
import Canon.Lemmas.FockGoncharov.ModuliStack.Generators
import Canon.Lemmas.FockGoncharov.ModuliStack.PunctureRepresentation
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The framed representation of a framed local system

With generators of the fundamental group of a punctured surface, a framed local system over a field
`K` is, up to isomorphism, a framed representation into `PGL_m(K)` up to the action of `PGL_m(K)`.

## Main definitions and statements

* `FockGoncharov.PunctureGenerators.toDiscs`: the discs of a system of generators.
* `FockGoncharov.PunctureGenerators.represents_iff`: the framed representation on the generators is
  that of the fundamental group, read there.
* `FockGoncharov.PunctureGenerators.existsUnique_represents`: each framed local system has exactly
  one framed representation.
* `FockGoncharov.PunctureGenerators.exists_represents`: every framed representation occurs.
* `FockGoncharov.PunctureGenerators.isIsomorphic_iff`: framed local systems are isomorphic exactly
  when their framed representations lie in one orbit.
-/

open CategoryTheory Matrix Topology Filter FundamentalGroup ComparisonTheorems.FramedModuli
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

universe u

namespace MatrixAut

variable {m : ℕ} {K : Type*} [Field K]

/-- The automorphism of the algebra of matrices given by an element of `PGL_m(K)`. -/
def ofProj : PGL(m, K) →* MatrixAut m K :=
  ProjGenLinGroup.lift conj (MonoidHom.ext fun c => by
    rw [MonoidHom.comp_apply, MonoidHom.one_apply, ← map_one conj, conj_eq_conj_iff]
    simp)

@[simp]
theorem ofProj_mk (u : GL (Fin m) K) : ofProj (ProjGenLinGroup.mk u) = conj u :=
  rfl

/-- The elements of `PGL_m(K)` are the automorphisms of the algebra of matrices. -/
theorem bijective_ofProj : Function.Bijective (ofProj : PGL(m, K) → MatrixAut m K) := by
  refine ⟨fun a b h => ?_, fun e => ?_⟩
  · obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := ProjGenLinGroup.mk_surjective b
    exact conj_eq_conj_iff.1 h
  · obtain ⟨u, rfl⟩ := conj_surjective e
    exact ⟨.mk u, rfl⟩

theorem conj_rel_iff {u v : GL (Fin m) K} :
    (conj u : MatrixAut m K ⧸ borel m K) = conj v ↔ (u : Flag K m) = v := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, conj_mem_borel_iff]
  rfl

/-- The coset of automorphisms of the algebra of matrices given by a flag. -/
def ofFlag (F : Flag K m) : MatrixAut m K ⧸ borel m K :=
  Quotient.liftOn' F (fun u => conj u) fun _ _ h => conj_rel_iff.2 (Quotient.sound' h)

@[simp]
theorem ofFlag_mk (u : GL (Fin m) K) : ofFlag (u : Flag K m) = (conj u : MatrixAut m K) :=
  rfl

theorem bijective_ofFlag : Function.Bijective (ofFlag : Flag K m → MatrixAut m K ⧸ borel m K) := by
  refine ⟨fun F G h => ?_, fun q => ?_⟩
  · induction F using QuotientGroup.induction_on with
    | H u => induction G using QuotientGroup.induction_on with | H v => exact conj_rel_iff.1 h
  · induction q using QuotientGroup.induction_on with
    | H e =>
      obtain ⟨u, rfl⟩ := conj_surjective e
      exact ⟨u, rfl⟩

theorem ofFlag_smul (a : PGL(m, K)) (F : Flag K m) : ofFlag (a • F) = ofProj a • ofFlag F := by
  obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_surjective a
  induction F using QuotientGroup.induction_on with
  | H v =>
    show (conj (u * v) : MatrixAut m K ⧸ borel m K) = (conj u * conj v : MatrixAut m K)
    rw [map_mul]

end MatrixAut

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}

namespace PunctureGenerators

variable (S : PunctureGenerators P x₀ g n)

/-- The number of a puncture. -/
def index : P ≃ Fin n :=
  (Equiv.ofBijective _ S.bijective_disc_zero).symm

theorem puncture_index (p : P) : S.puncture (S.index p) = p :=
  (Equiv.ofBijective _ S.bijective_disc_zero).apply_symm_apply p

theorem disc_index_zero (p : P) : S.disc (S.index p) 0 = p :=
  congrArg Subtype.val (S.puncture_index p)

/-- The discs about the punctures. -/
def toDiscs : Discs P x₀ :=
  .ofCharts (φ := fun p => S.disc (S.index p)) (fun _ => S.isOpenEmbedding_disc _)
    S.disc_index_zero (fun _ _ => (S.disc_mem_iff _ _).1)
    (base := fun p => S.circle (S.index p) 1) (fun _ => ⟨1, (S.circle_apply _ 1).symm⟩)
    fun p => S.arc (S.index p)

/-- The relation between the generators. -/
theorem relation : (List.ofFn fun i => ⁅S.α i, S.β i⁆).prod * (List.ofFn S.γ).prod = 1 := by
  have h : puncturedRelator g n ∈ (FreeGroup.lift (Sum.elim S.α (Sum.elim S.β S.γ))).ker := by
    rw [S.ker_lift]
    exact Subgroup.subset_normalClosure rfl
  simpa [puncturedRelator, map_list_prod, List.map_ofFn, Function.comp_def] using h

/-- A loop moved along a path is the loop that runs back along it, round, and forth. -/
theorem mulEquivOfPath_fromPath {X : Type*} [TopologicalSpace X] {x y : X} (q : Path x y)
    (δ : Path y y) : fundamentalGroupMulEquivOfPath q (fromPath ⟦(q.trans δ).trans q.symm⟧) =
      fromPath (Path.Homotopic.Quotient.mk δ) := by
  let c := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)
  let l := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ)
  show Groupoid.inv c ≫ ((c ≫ l) ≫ Groupoid.inv c) ≫ c = l
  simp

/-- The loop round a puncture runs along the arc to the circle, round it, and back. -/
theorem γ_eq_fromPath (j : Fin n) : S.γ j = fromPath
    ⟦((S.arc j).trans (circleLoop (S.circle j))).trans (S.arc j).symm⟧ :=
  (fundamentalGroupMulEquivOfPath (S.arc j)).injective
    ((S.γ_eq j).trans (mulEquivOfPath_fromPath _ _).symm)

/-- The loops in a disc about a puncture are the powers of its unit circle. -/
theorem fromPath_mem_zpowers (j : Fin n) (δ : Path (S.circle j 1) (S.circle j 1))
    (hδ : ∀ t, (δ t : M) ∈ Set.range (S.disc j)) :
    fromPath (Path.Homotopic.Quotient.mk δ) ∈
      Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk (circleLoop (S.circle j)))) := by
  let f : C(ℂˣ, ↥((P : Set M)ᶜ)) :=
    ⟨fun w => ⟨S.disc j w, fun h => w.ne_zero ((S.disc_mem_iff j _).1 h)⟩,
      ((S.isOpenEmbedding_disc j).continuous.comp Units.continuous_val).subtype_mk _⟩
  have hf : IsEmbedding f := .of_comp f.continuous continuous_subtype_val
    ((S.isOpenEmbedding_disc j).isEmbedding.comp Units.isEmbedding_val₀)
  have hc : ∀ z, f (Manifold.PuncturedTangentBundle.unitsCircle z) = S.circle j z := fun z =>
    Subtype.ext (S.circle_apply j z).symm
  obtain ⟨δ', hδ'⟩ := exists_path_map_eq hf (δ.cast (hc 1) (hc 1)) fun t => by
    obtain ⟨w, hw⟩ := hδ t
    exact ⟨Units.mk0 w fun h => (δ t).2 (by
      rw [← hw]; exact (S.disc_mem_iff j w).2 h), Subtype.ext hw⟩
  refine mem_zpowers_of_lift f (circleLoop Manifold.PuncturedTangentBundle.unitsCircle)
    (forall_mem_zpowers_of_homotopyEquiv_circle
      Manifold.PuncturedTangentBundle.unitsDirectionHomotopyEquiv _
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun t => (Manifold.PuncturedTangentBundle.unitsDirection_unitsCircle _).symm) (by simp))
    _ (fun t => hc _) δ δ' fun t => DFunLike.congr_fun hδ' t

/-- The loops that run to the disc about a puncture, in it, and back are the powers of the loop
round the puncture. -/
theorem fromPath_trans_mem_zpowers (j : Fin n) (δ : Path (S.circle j 1) (S.circle j 1))
    (hδ : ∀ t, (δ t : M) ∈ Set.range (S.disc j)) :
    fromPath ⟦((S.arc j).trans δ).trans (S.arc j).symm⟧ ∈ Subgroup.zpowers (S.γ j) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (S.fromPath_mem_zpowers j δ hδ)
  refine Subgroup.mem_zpowers_iff.2 ⟨k, (fundamentalGroupMulEquivOfPath (S.arc j)).injective ?_⟩
  rw [map_zpow, S.γ_eq, hk, mulEquivOfPath_fromPath]

variable {K : Type} [Field K]

/-- A framed representation of the fundamental group, read on the generators. -/
def toPoint (r : PunctureRepresentation K S.toDiscs m) :
    FramedRepresentation (MatrixAut m K) (MatrixAut.borel m K) g n
      (some : Fin n → Option (Fin n)) where
  α i := .ofProj (r.hom (S.α i))
  β i := .ofProj (r.hom (S.β i))
  γ j := .ofProj (r.hom (S.γ j))
  flag j := MatrixAut.ofFlag (r.flag (S.puncture j))
  relation := by
    have h := congrArg (MatrixAut.ofProj.comp r.hom) S.relation
    rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, map_one] at h
    simpa only [Function.comp_def, map_commutatorElement, MonoidHom.comp_apply] using h
  mem_stabilizer := by
    rintro j _ ⟨⟩
    obtain ⟨p, rfl⟩ := S.index.surjective j
    rw [← MatrixAut.ofFlag_smul, γ_eq_fromPath, puncture_index]
    exact congrArg MatrixAut.ofFlag (r.fixed p _ fun t => ⟨_, (S.circle_apply _ _).symm⟩)

/-- The action of `PGL_m(K)` on both sides. -/
theorem toPoint_smul (a : PGL(m, K)) (r : PunctureRepresentation K S.toDiscs m) :
    S.toPoint (a • r) = MatrixAut.ofProj a • S.toPoint r := by
  refine FramedRepresentation.ext (funext fun i => ?_) (funext fun i => ?_)
    (funext fun j => ?_) (funext fun j => MatrixAut.ofFlag_smul a _)
  all_goals exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _))

/-- There is a homomorphism with given values at the generators. -/
theorem exists_monoidHom {G : Type*} [Group G] {a b : Fin g → G} {c : Fin n → G}
    (h : (List.ofFn fun i => ⁅a i, b i⁆).prod * (List.ofFn c).prod = 1) :
    ∃ f : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* G,
      (∀ i, f (S.α i) = a i) ∧ (∀ i, f (S.β i) = b i) ∧ ∀ j, f (S.γ j) = c j := by
  have hk : (FreeGroup.lift (Sum.elim S.α (Sum.elim S.β S.γ))).ker ≤
      (FreeGroup.lift (Sum.elim a (Sum.elim b c))).ker := by
    rw [S.ker_lift]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    simpa [puncturedRelator, map_list_prod, List.map_ofFn, Function.comp_def] using h
  have key := fun y => MonoidHom.liftOfRightInverse_comp_apply _ _
    (Function.rightInverse_surjInv S.surjective_lift) ⟨_, hk⟩ (FreeGroup.of y)
  simp only [FreeGroup.lift_apply_of] at key
  exact ⟨_, fun i => key (.inl i), fun i => key (.inr (.inl i)), fun j => key (.inr (.inr j))⟩

/-- **Framed representations of the fundamental group are those on the generators.** -/
theorem bijective_toPoint :
    Function.Bijective (S.toPoint : PunctureRepresentation K S.toDiscs m → _) := by
  refine ⟨fun r r' h => ?_, fun r => ?_⟩
  · have hg : ∀ y, r.hom (Sum.elim S.α (Sum.elim S.β S.γ) y) =
        r'.hom (Sum.elim S.α (Sum.elim S.β S.γ) y) := fun y => MatrixAut.bijective_ofProj.1 (by
      rcases y with i | i | j
      · exact congrFun (congrArg FramedRepresentation.α h) i
      · exact congrFun (congrArg FramedRepresentation.β h) i
      · exact congrFun (congrArg FramedRepresentation.γ h) j)
    refine PunctureRepresentation.ext (MonoidHom.ext fun x => ?_) (funext fun p => ?_)
    · obtain ⟨w, rfl⟩ := S.surjective_lift x
      exact DFunLike.congr_fun (FreeGroup.ext_hom (r.hom.comp _) (r'.hom.comp _) fun y => by
        simpa using hg y) w
    · have e := congrFun (congrArg FramedRepresentation.flag h) (S.index p)
      rw [← S.puncture_index p]
      exact MatrixAut.bijective_ofFlag.1 e
  · choose a ha using fun i => MatrixAut.bijective_ofProj.2 (r.α i)
    choose b hb using fun i => MatrixAut.bijective_ofProj.2 (r.β i)
    choose c hc using fun j => MatrixAut.bijective_ofProj.2 (r.γ j)
    choose F hF using fun j => MatrixAut.bijective_ofFlag.2 (r.flag j)
    obtain ⟨f, hfa, hfb, hfc⟩ := S.exists_monoidHom (a := a) (b := b) (c := c)
      (MatrixAut.bijective_ofProj.1 (by
        rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, map_one]
        simpa only [Function.comp_def, map_commutatorElement, ha, hb, hc] using r.relation))
    have hfix : ∀ j, c j • F j = F j := fun j => MatrixAut.bijective_ofFlag.1 (by
      rw [MatrixAut.ofFlag_smul, hc, hF]
      exact r.mem_stabilizer j j rfl)
    refine ⟨⟨f, fun p => F (S.index p), fun p δ hδ => ?_⟩, FramedRepresentation.ext
      (funext fun i => ?_) (funext fun i => ?_) (funext fun j => ?_) (funext fun j => ?_)⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (S.fromPath_trans_mem_zpowers _ δ hδ)
      refine (congrArg (f · • F (S.index p)) hk).symm.trans ?_
      rw [map_zpow, hfc]
      exact (MulAction.stabilizer PGL(m, K) (F (S.index p))).zpow_mem (hfix _) k
    · exact (congrArg _ (hfa i)).trans (ha i)
    · exact (congrArg _ (hfb i)).trans (hb i)
    · exact (congrArg _ (hfc j)).trans (hc j)
    · obtain ⟨p, rfl⟩ := S.index.surjective j
      refine (congrArg (fun p => MatrixAut.ofFlag (F (S.index p))) (S.puncture_index p)).trans ?_
      exact hF _

/-- The framed representation of a system on the generators is that of the fundamental group. -/
theorem represents_iff {L : FramedLocalSystem K m P} {r : FramedRepresentation
      (MatrixAut m K) (MatrixAut.borel m K) g n (some : Fin n → Option (Fin n))} :
    S.Represents L r ↔
      ∃ r' : PunctureRepresentation K S.toDiscs m, r'.IsOf L ∧ S.toPoint r' = r := by
  constructor
  · intro h
    obtain ⟨r', hr'⟩ := PunctureRepresentation.exists_isOf S.toDiscs L
    refine ⟨r', hr', FramedRepresentation.ext (funext fun i => ?_) (funext fun i => ?_)
      (funext fun j => ?_) (funext fun j => ?_)⟩
    · obtain ⟨u, hu, e⟩ := h.α i
      rw [e, ← MatrixAut.ofProj_mk, ← hu, hr'.1]
      rfl
    · obtain ⟨u, hu, e⟩ := h.β i
      rw [e, ← MatrixAut.ofProj_mk, ← hu, hr'.1]
      rfl
    · obtain ⟨u, hu, e⟩ := h.γ j
      rw [e, ← MatrixAut.ofProj_mk, ← hu, hr'.1]
      rfl
    · obtain ⟨u, hu, e⟩ := h.flag j
      rw [hu, ← MatrixAut.ofFlag_mk]
      refine congrArg MatrixAut.ofFlag ?_
      obtain ⟨p, rfl⟩ := S.index.surjective j
      rw [S.disc_index_zero, S.puncture_index] at e
      rw [S.puncture_index]
      obtain ⟨z, ⟨hz, hz'⟩, γ', hγ'⟩ :=
        PunctureRepresentation.exists_path (D := S.toDiscs) ((hr'.2 p).and e)
      exact smul_left_cancel _ ((hz γ' hγ').symm.trans (hz' γ' hγ'))
  · rintro ⟨r', h, rfl⟩
    have key : ∀ c, ∃ u : GL (Fin m) K, L.monodromy x₀ c = ProjGenLinGroup.mk u ∧
        MatrixAut.ofProj (r'.hom c) = MatrixAut.conj u := fun c => by
      obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_surjective (r'.hom c)
      exact ⟨u, by rw [h.1, hu], by rw [← hu]; rfl⟩
    refine ⟨fun i => key _, fun i => key _, fun j => key _, fun j => ?_⟩
    obtain ⟨p, rfl⟩ := S.index.surjective j
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (r'.flag p)
    rw [S.disc_index_zero, S.puncture_index]
    refine ⟨u, ?_, ?_⟩
    · show MatrixAut.ofFlag (r'.flag (S.puncture (S.index p))) = _
      rw [S.puncture_index, ← hu]
      rfl
    · rw [hu]
      exact h.2 p

/-- Every framed local system has exactly one framed representation. -/
theorem existsUnique_represents (L : FramedLocalSystem K m P) : ∃! r, S.Represents L r := by
  obtain ⟨r, hr⟩ := PunctureRepresentation.exists_isOf S.toDiscs L
  refine ⟨S.toPoint r, S.represents_iff.2 ⟨r, hr, rfl⟩, fun r' h => ?_⟩
  obtain ⟨r'', h'', rfl⟩ := S.represents_iff.1 h
  rw [h''.eq hr]

variable [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- **Every framed representation over a field** is that of a framed local system. -/
theorem exists_represents (r : FramedRepresentation (MatrixAut m K) (MatrixAut.borel m K) g n
    (some : Fin n → Option (Fin n))) : ∃ L : FramedLocalSystem K m P, S.Represents L r := by
  obtain ⟨r, rfl⟩ := S.bijective_toPoint.2 r
  obtain ⟨L, hL⟩ := r.exists_isOf_eq
  exact ⟨L, S.represents_iff.2 ⟨r, hL, rfl⟩⟩

/-- **Framed local systems are isomorphic exactly when their framed representations lie in one orbit
of `PGL_m(K)`.** -/
theorem isIsomorphic_iff {L L' : FramedLocalSystem K m P} {r r' : FramedRepresentation
      (MatrixAut m K) (MatrixAut.borel m K) g n (some : Fin n → Option (Fin n))}
    (h : S.Represents L r) (h' : S.Represents L' r') :
    L.IsIsomorphic L' ↔ ∃ a : MatrixAut m K, a • r = r' := by
  obtain ⟨r, hr, rfl⟩ := S.represents_iff.1 h
  obtain ⟨r', hr', rfl⟩ := S.represents_iff.1 h'
  rw [PunctureRepresentation.isIsomorphic_iff hr hr', MatrixAut.bijective_ofProj.2.exists]
  simp only [← toPoint_smul, S.bijective_toPoint.1.eq_iff]

end PunctureGenerators

end FockGoncharov
