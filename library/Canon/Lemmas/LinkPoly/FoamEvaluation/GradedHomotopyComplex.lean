/-
Homotopy equivalences of foam complexes that keep the degrees.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopy

/-!
# Graded homotopy equivalences of foam complexes

Homotopy equivalence of foam complexes keeping the degrees is the same as the existence of the
data of `GlFoam.GradedHomotopyPair`.  Hence it is an equivalence relation on diagrams, it passes to `x₁ = … = x_N = 0` with any coefficients, and it gives
isomorphisms of both homologies in every bidegree.

* `GlFoam.DrawnDiagram.gradedHomotopyEquivalent_iff`: the criterion.
* `GlFoam.DrawnDiagram.GradedHomotopyEquivalent.special`: specialisation.
* `GlFoam.DrawnDiagram.GradedHomotopyEquivalent.nonempty_foamHomology_equiv`,
  `GlFoam.DrawnDiagram.GradedHomotopyEquivalent.nonempty_specialHomology_equiv`: the homologies.
-/

open CategoryTheory

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- A homotopy equivalence of two cochain complexes of modules, written with linear maps. -/
theorem gradedHomotopyPair_of_homotopyEquiv {R k : Type} [CommRing R] [CommRing k]
    {A B : ℤ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, Module k (B i)]
    {d : ∀ i i', A i →ₗ[R] A i'} {d' : ∀ i i', B i →ₗ[R] B i'}
    {P : ∀ i, ℤ → Submodule k (A i)} {P' : ∀ i, ℤ → Submodule k (B i)}
    {sqA : ∀ i, ModuleCat.ofHom (d i (i + 1)) ≫ ModuleCat.ofHom (d (i + 1) (i + 1 + 1)) = 0}
    {sqB : ∀ i, ModuleCat.ofHom (d' i (i + 1)) ≫ ModuleCat.ofHom (d' (i + 1) (i + 1 + 1)) = 0}
    (e : HomotopyEquiv
      (CochainComplex.of (fun i => ModuleCat.of R (A i))
        (fun i => ModuleCat.ofHom (d i (i + 1))) sqA)
      (CochainComplex.of (fun i => ModuleCat.of R (B i))
        (fun i => ModuleCat.ofHom (d' i (i + 1))) sqB))
    (hf : ∀ i j (x : A i), x ∈ P i j → (e.hom.f i).hom x ∈ P' i j)
    (hg : ∀ i j (y : B i), y ∈ P' i j → (e.inv.f i).hom y ∈ P i j)
    (hu : ∀ i j (x : A i), x ∈ P i j → (e.homotopyHomInvId.hom i (i - 1)).hom x ∈ P (i - 1) j)
    (hv : ∀ i j (y : B i), y ∈ P' i j →
      (e.homotopyInvHomId.hom i (i - 1)).hom y ∈ P' (i - 1) j) :
    GradedHomotopyPair k d d' P P' := by
  have hA : ∀ i, (CochainComplex.of (fun i => ModuleCat.of R (A i))
      (fun i => ModuleCat.ofHom (d i (i + 1))) sqA).d i (i + 1) =
        ModuleCat.ofHom (d i (i + 1)) := fun i =>
    CochainComplex.of_d (fun i => ModuleCat.of R (A i)) (fun i => ModuleCat.ofHom (d i (i + 1))) i
  have hB : ∀ i, (CochainComplex.of (fun i => ModuleCat.of R (B i))
      (fun i => ModuleCat.ofHom (d' i (i + 1))) sqB).d i (i + 1) =
        ModuleCat.ofHom (d' i (i + 1)) := fun i =>
    CochainComplex.of_d (fun i => ModuleCat.of R (B i)) (fun i => ModuleCat.ofHom (d' i (i + 1))) i
  have heq : ∀ {i i₀ : ℤ}, i₀ + 1 = i → i₀ = i - 1 := by omega
  refine ⟨fun i => (e.hom.f i).hom, fun i => (e.inv.f i).hom,
    fun i i' => (e.homotopyHomInvId.hom i i').hom, fun i i' => (e.homotopyInvHomId.hom i i').hom,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hf, hg⟩, ?_, ?_⟩
  · rintro i _ rfl x
    have h := congrArg ModuleCat.Hom.hom (e.hom.comm i (i + 1))
    erw [hA, hB] at h
    exact (LinearMap.congr_fun h x).symm
  · rintro i _ rfl x
    have h := congrArg ModuleCat.Hom.hom (e.inv.comm i (i + 1))
    erw [hA, hB] at h
    exact (LinearMap.congr_fun h x).symm
  · rintro i₀ _ _ rfl rfl x
    have h := e.homotopyHomInvId.comm (i₀ + 1)
    rw [dNext_eq (i' := i₀ + 1 + 1) _ rfl, prevD_eq (j' := i₀) _ rfl] at h
    erw [hA, hA] at h
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x).trans ?_
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, HomologicalComplex.id_f, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
    abel
  · rintro i₀ _ _ rfl rfl x
    have h := e.homotopyInvHomId.comm (i₀ + 1)
    rw [dNext_eq (i' := i₀ + 1 + 1) _ rfl, prevD_eq (j' := i₀) _ rfl] at h
    erw [hB, hB] at h
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x).trans ?_
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, HomologicalComplex.id_f, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
    abel
  · intro i i' hi
    obtain rfl := heq hi
    exact hu i
  · intro i i' hi
    obtain rfl := heq hi
    exact hv i

open Classical in
/-- Linear maps that form homotopy inverse pairs give a homotopy equivalence of cochain complexes
whose maps and homotopies keep the parts. -/
theorem exists_homotopyEquiv_of_pair {R k : Type} [CommRing R] [CommRing k]
    {A B : ℤ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, Module k (B i)]
    {d : ∀ i i', A i →ₗ[R] A i'} {d' : ∀ i i', B i →ₗ[R] B i'}
    {P : ∀ i, ℤ → Submodule k (A i)} {P' : ∀ i, ℤ → Submodule k (B i)}
    {sqA : ∀ i, ModuleCat.ofHom (d i (i + 1)) ≫ ModuleCat.ofHom (d (i + 1) (i + 1 + 1)) = 0}
    {sqB : ∀ i, ModuleCat.ofHom (d' i (i + 1)) ≫ ModuleCat.ofHom (d' (i + 1) (i + 1 + 1)) = 0}
    (h : GradedHomotopyPair k d d' P P') :
    ∃ e : HomotopyEquiv
      (CochainComplex.of (fun i => ModuleCat.of R (A i))
        (fun i => ModuleCat.ofHom (d i (i + 1))) sqA)
      (CochainComplex.of (fun i => ModuleCat.of R (B i))
        (fun i => ModuleCat.ofHom (d' i (i + 1))) sqB),
      (∀ i j (x : A i), x ∈ P i j → (e.hom.f i).hom x ∈ P' i j) ∧
        (∀ i j (y : B i), y ∈ P' i j → (e.inv.f i).hom y ∈ P i j) ∧
        (∀ i j (x : A i), x ∈ P i j →
          (e.homotopyHomInvId.hom i (i - 1)).hom x ∈ P (i - 1) j) ∧
        ∀ i j (y : B i), y ∈ P' i j →
          (e.homotopyInvHomId.hom i (i - 1)).hom y ∈ P' (i - 1) j := by
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := h
  have hA : ∀ i, (CochainComplex.of (fun i => ModuleCat.of R (A i))
      (fun i => ModuleCat.ofHom (d i (i + 1))) sqA).d i (i + 1) =
        ModuleCat.ofHom (d i (i + 1)) := fun i =>
    CochainComplex.of_d (fun i => ModuleCat.of R (A i)) (fun i => ModuleCat.ofHom (d i (i + 1))) i
  have hB : ∀ i, (CochainComplex.of (fun i => ModuleCat.of R (B i))
      (fun i => ModuleCat.ofHom (d' i (i + 1))) sqB).d i (i + 1) =
        ModuleCat.ofHom (d' i (i + 1)) := fun i =>
    CochainComplex.of_d (fun i => ModuleCat.of R (B i)) (fun i => ModuleCat.ofHom (d' i (i + 1))) i
  refine ⟨⟨⟨fun i => ModuleCat.ofHom (f i), ?_⟩, ⟨fun i => ModuleCat.ofHom (g i), ?_⟩,
    ⟨fun i i' => if i' + 1 = i then ModuleCat.ofHom (u i i') else 0, ?_, ?_⟩,
    ⟨fun i i' => if i' + 1 = i then ModuleCat.ofHom (v i i') else 0, ?_, ?_⟩⟩,
    pf, pg, ?_, ?_⟩
  · rintro i _ rfl
    erw [hA, hB]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (hf i (i + 1) rfl x).symm)
  · rintro i _ rfl
    erw [hA, hB]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (hg i (i + 1) rfl x).symm)
  · intro i i' hi
    exact if_neg hi
  · intro i
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq (i' := i₀ + 1 + 1) _ rfl, prevD_eq (j' := i₀) _ rfl, if_pos rfl, if_pos rfl]
    erw [hA, hA]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_coe, id_eq]
    rw [hgf i₀ (i₀ + 1) (i₀ + 1 + 1) rfl rfl]
    abel
  · intro i i' hi
    exact if_neg hi
  · intro i
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq (i' := i₀ + 1 + 1) _ rfl, prevD_eq (j' := i₀) _ rfl, if_pos rfl, if_pos rfl]
    erw [hB, hB]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_coe, id_eq]
    rw [hfg i₀ (i₀ + 1) (i₀ + 1 + 1) rfl rfl]
    abel
  · intro i j x hx
    simp only [sub_add_cancel, if_true, ModuleCat.hom_ofHom]
    exact pu i (i - 1) (by omega) j x hx
  · intro i j x hx
    simp only [sub_add_cancel, if_true, ModuleCat.hom_ofHom]
    exact pv i (i - 1) (by omega) j x hx

section Piece

variable {R : Type} [CommRing R] {A B : ℤ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] {d : ∀ i i', A i →ₗ[R] A i'}
  {d' : ∀ i i', B i →ₗ[R] B i'} {P : ∀ i, ℤ → Submodule R (A i)} {P' : ∀ i, ℤ → Submodule R (B i)}

/-- Homotopy inverse maps keeping the degrees give homotopy inverse maps between the pieces of
one degree. -/
theorem GradedHomotopyPair.piece (hp : GradedHomotopyPair R d d' P P') (j : ℤ)
    (dA : ∀ i i', P i j →ₗ[R] P i' j) (dB : ∀ i i', P' i j →ₗ[R] P' i' j)
    (hA : ∀ i i', i + 1 = i' → ∀ x, (dA i i' x : A i') = d i i' x)
    (hB : ∀ i i', i + 1 = i' → ∀ x, (dB i i' x : B i') = d' i i' x) :
    GradedHomotopyPair R (A := fun i => P i j) (B := fun i => P' i j) dA dB (fun _ _ => ⊤)
      (fun _ _ => ⊤) := by
  classical
  obtain ⟨f, g, u, v, ⟨hf, hg⟩, ⟨hgf, hfg⟩, ⟨pf, pg⟩, pu, pv⟩ := hp
  let u' : ∀ i i', P i j →ₗ[R] P i' j :=
    fun i i' => if hi : i' + 1 = i then (u i i').restrict (pu i i' hi j) else 0
  let v' : ∀ i i', P' i j →ₗ[R] P' i' j :=
    fun i i' => if hi : i' + 1 = i then (v i i').restrict (pv i i' hi j) else 0
  have hu : ∀ i i', i' + 1 = i → ∀ x, (u' i i' x : A i') = u i i' x := fun i i' hi x => by
    simp only [u', dif_pos hi]
    rfl
  have hv : ∀ i i', i' + 1 = i → ∀ x, (v' i i' x : B i') = v i i' x := fun i i' hi x => by
    simp only [v', dif_pos hi]
    rfl
  refine ⟨fun i => (f i).restrict (pf i j), fun i => (g i).restrict (pg i j), u', v', ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial⟩
  · intro i i' hi x
    refine Subtype.ext ?_
    rw [hB i i' hi]
    exact (congrArg (f i') (hA i i' hi x)).trans (hf i i' hi x.1)
  · intro i i' hi x
    refine Subtype.ext ?_
    rw [hA i i' hi]
    exact (congrArg (g i') (hB i i' hi x)).trans (hg i i' hi x.1)
  · intro i₀ i i₁ h₀ h₁ x
    refine Subtype.ext ?_
    rw [Submodule.coe_add, Submodule.coe_add, hA i₀ i h₀, hu i i₀ h₀, hu i₁ i h₁, hA i i₁ h₁]
    exact hgf i₀ i i₁ h₀ h₁ x.1
  · intro i₀ i i₁ h₀ h₁ x
    refine Subtype.ext ?_
    rw [Submodule.coe_add, Submodule.coe_add, hB i₀ i h₀, hv i i₀ h₀, hv i₁ i h₁, hB i i₁ h₁]
    exact hfg i₀ i i₁ h₀ h₁ x.1

/-- The pieces of one degree of equivalent complexes are equivalent complexes. -/
theorem GradedHomotopyPair.nonempty_homotopyEquiv_piece (hp : GradedHomotopyPair R d d' P P')
    (j : ℤ) (sA : ∀ i, ∀ x ∈ P i j, d i (i + 1) x ∈ P (i + 1) j)
    (sB : ∀ i, ∀ x ∈ P' i j, d' i (i + 1) x ∈ P' (i + 1) j)
    (sqA : ∀ i, ModuleCat.ofHom ((d i (i + 1)).restrict (sA i)) ≫
      ModuleCat.ofHom ((d (i + 1) (i + 1 + 1)).restrict (sA (i + 1))) = 0)
    (sqB : ∀ i, ModuleCat.ofHom ((d' i (i + 1)).restrict (sB i)) ≫
      ModuleCat.ofHom ((d' (i + 1) (i + 1 + 1)).restrict (sB (i + 1))) = 0) :
    Nonempty (HomotopyEquiv
      (CochainComplex.of (fun i => ModuleCat.of R (P i j))
        (fun i => ModuleCat.ofHom ((d i (i + 1)).restrict (sA i))) sqA)
      (CochainComplex.of (fun i => ModuleCat.of R (P' i j))
        (fun i => ModuleCat.ofHom ((d' i (i + 1)).restrict (sB i))) sqB)) := by
  classical
  let dA : ∀ i i', P i j →ₗ[R] P i' j := fun i i' =>
    if h : i + 1 = i' then (d i i').restrict (fun x hx => by subst h; exact sA i x hx) else 0
  let dB : ∀ i i', P' i j →ₗ[R] P' i' j := fun i i' =>
    if h : i + 1 = i' then (d' i i').restrict (fun x hx => by subst h; exact sB i x hx) else 0
  have hA : ∀ i i', i + 1 = i' → ∀ x, (dA i i' x : A i') = d i i' x := fun i i' h x => by
    simp only [dA, dif_pos h]
    rfl
  have hB : ∀ i i', i + 1 = i' → ∀ x, (dB i i' x : B i') = d' i i' x := fun i i' h x => by
    simp only [dB, dif_pos h]
    rfl
  have eA : (fun i => ModuleCat.ofHom ((d i (i + 1)).restrict (sA i))) =
      fun i => ModuleCat.ofHom (dA i (i + 1)) := funext fun i => by simp [dA]
  have eB : (fun i => ModuleCat.ofHom ((d' i (i + 1)).restrict (sB i))) =
      fun i => ModuleCat.ofHom (dB i (i + 1)) := funext fun i => by simp [dB]
  simp only [eA, eB]
  obtain ⟨e, -⟩ := exists_homotopyEquiv_of_pair (hp.piece j dA dB hA hB)
    (sqA := fun i => by rw [← congrFun eA i, ← congrFun eA (i + 1)]; exact sqA i)
    (sqB := fun i => by rw [← congrFun eB i, ← congrFun eB (i + 1)]; exact sqB i)
  exact ⟨e⟩

end Piece

namespace DrawnDiagram

variable {N : ℕ} {k : Type} [CommRing k] {D D' D'' : DrawnDiagram}

/-- Homotopy equivalence keeping the degrees, written with linear maps. -/
theorem gradedHomotopyEquivalent_iff :
    GradedHomotopyEquivalent N k D D' ↔ GradedHomotopyPair k (D.differential N k)
      (D'.differential N k) (D.chainPart N k) (D'.chainPart N k) := by
  constructor
  · rintro ⟨e, he⟩
    exact gradedHomotopyPair_of_homotopyEquiv
      (sqA := fun i => ModuleCat.hom_ext (D.differential_comp N k i))
      (sqB := fun i => ModuleCat.hom_ext (D'.differential_comp N k i)) e
      (fun i j x hx => (he i).1 j ⟨x, hx, rfl⟩) (fun i j x hx => (he i).2.1 j ⟨x, hx, rfl⟩)
      (fun i j x hx => (he i).2.2.1 j ⟨x, hx, rfl⟩)
      (fun i j x hx => (he i).2.2.2 j ⟨x, hx, rfl⟩)
  · intro hp
    obtain ⟨e, hf, hg, hu, hv⟩ := exists_homotopyEquiv_of_pair hp
      (sqA := fun i => ModuleCat.hom_ext (D.differential_comp N k i))
      (sqB := fun i => ModuleCat.hom_ext (D'.differential_comp N k i))
    refine ⟨e, fun i => ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hf i j x hx
    · rintro _ ⟨x, hx, rfl⟩; exact hg i j x hx
    · rintro _ ⟨x, hx, rfl⟩; exact hu i j x hx
    · rintro _ ⟨x, hx, rfl⟩; exact hv i j x hx

/-- A complex is homotopy equivalent to itself keeping the degrees. -/
theorem GradedHomotopyEquivalent.refl : GradedHomotopyEquivalent N k D D :=
  gradedHomotopyEquivalent_iff.2 (.refl _ _)

/-- Homotopy equivalence keeping the degrees is symmetric. -/
theorem GradedHomotopyEquivalent.symm (h : GradedHomotopyEquivalent N k D D') :
    GradedHomotopyEquivalent N k D' D :=
  gradedHomotopyEquivalent_iff.2 (gradedHomotopyEquivalent_iff.1 h).symm

/-- Homotopy equivalence keeping the degrees is transitive. -/
theorem GradedHomotopyEquivalent.trans (h : GradedHomotopyEquivalent N k D D')
    (h' : GradedHomotopyEquivalent N k D' D'') : GradedHomotopyEquivalent N k D D'' :=
  gradedHomotopyEquivalent_iff.2
    ((gradedHomotopyEquivalent_iff.1 h).trans (gradedHomotopyEquivalent_iff.1 h'))

variable (D N k) in
/-- The scalars of the ground ring act on the chains through symmetric polynomials. -/
theorem isScalarTower_chain (i : ℤ) : IsScalarTower k (SymPoly N k) (D.Chain N k i) :=
  ⟨fun a b x => funext fun r => smul_assoc a b (x r)⟩

variable (L : Type) [CommRing L] [Algebra k L]

/-- The specialised complexes of equivalent diagrams, written with linear maps. -/
theorem GradedHomotopyEquivalent.specialPair (h : GradedHomotopyEquivalent N k D D') :
    GradedHomotopyPair L (D.specialDifferential N k L) (D'.specialDifferential N k L)
      (D.specialPart N k L) (D'.specialPart N k L) := by
  have hp := gradedHomotopyEquivalent_iff.1 h
  have := isScalarTower_chain N k D
  have := isScalarTower_chain N k D'
  exact GradedHomotopyPair.specialise L (augmentationIdeal N k)
    (dq := D.reducedDifferential N k) (dq' := D'.reducedDifferential N k)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp

/-- Homotopy inverse maps keeping the degrees give equivalent complexes at zero. -/
theorem specialHomotopyEquivalent_of_pair
    (hp : GradedHomotopyPair L (D.specialDifferential N k L) (D'.specialDifferential N k L)
      (D.specialPart N k L) (D'.specialPart N k L)) :
    SpecialHomotopyEquivalent N k L D D' :=
  fun j => hp.nonempty_homotopyEquiv_piece j
    (fun i x hx => D.map_specialDifferential_le N k L i j ⟨x, hx, rfl⟩)
    (fun i x hx => D'.map_specialDifferential_le N k L i j ⟨x, hx, rfl⟩)
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (LinearMap.congr_fun (D.specialDifferential_comp N k L (D.isComplex N k) i) x.1)))
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (LinearMap.congr_fun (D'.specialDifferential_comp N k L (D'.isComplex N k) i) x.1)))

/-- Equivalent diagrams stay so at `x₁ = … = x_N = 0`, with any coefficients. -/
theorem GradedHomotopyEquivalent.special (h : GradedHomotopyEquivalent N k D D') :
    SpecialHomotopyEquivalent N k L D D' :=
  specialHomotopyEquivalent_of_pair L (h.specialPair L)

/-- Equivalent diagrams have the same homology over symmetric polynomials. -/
theorem GradedHomotopyEquivalent.nonempty_foamHomology_equiv
    (h : GradedHomotopyEquivalent N k D D') (i j : ℤ) :
    Nonempty (D.foamHomology N k i j ≃ₗ[k] D'.foamHomology N k i j) :=
  haveI := isScalarTower_chain N k D
  haveI := isScalarTower_chain N k D'
  (gradedHomotopyEquivalent_iff.1 h).nonempty_bigradedHomology_equiv i j

/-- Equivalent diagrams have the same homology at `x₁ = … = x_N = 0`. -/
theorem GradedHomotopyEquivalent.nonempty_specialHomology_equiv
    (h : GradedHomotopyEquivalent N k D D') (i j : ℤ) :
    Nonempty (D.specialHomology N k L i j ≃ₗ[L] D'.specialHomology N k L i j) :=
  (h.specialPair L).nonempty_bigradedHomology_equiv i j

end DrawnDiagram

end GlFoam
