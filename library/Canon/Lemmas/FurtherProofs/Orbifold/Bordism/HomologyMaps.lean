/-
The maps of homology which bordisms between two slices induce.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CutCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OneNeck

/-!
# Maps of homology

A bordism from one slice to another one induces a map of their homology, up to a sign.  If a part of
a four-orbifold is cut along a neck, then its map is the product of those of the two parts.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.homologyMap A`: the map which a matrix induces.
* `FurtherProofs.Orbifold.Bordism.IsMap X f`: the map `f` or `-f` is induced by `X`.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_isMap`: bordisms induce maps.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.exists_eq_smul`: **isomorphic bordisms** induce
  the same map, up to the sign.
* `FurtherProofs.Orbifold.Bordism.IsCylinder.isMap`: **cylinders** induce the identity.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isMap_comp`: **parts which are cut along a neck**
  induce products.
-/

open Function GaugeAnalysis.CubePages Manifold Matrix Set SingularInstanton
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join
open SingularCube (ofMatrix)

namespace FloerSlice

variable {N K P : FloerSlice} {A A' : Matrix N.Generator K.Generator ℤ}

/-- The map of homology which a matrix induces, if it commutes with the differentials. -/
def homologyMap (A : Matrix N.Generator K.Generator ℤ) : N.homology →+ K.homology :=
  inducedHom N.boundary K.boundary (ofMatrix A)

/-- **Homotopic matrices** induce the same map of homology, up to the sign. -/
theorem homologyMap_eq_smul (hA : N.differential * A = A * K.differential)
    (hA' : N.differential * A' = A' * K.differential) {e : ℤˣ}
    {b : Matrix N.Generator K.Generator ℤ}
    (h : A' = e • A + (N.differential * b + b * K.differential)) :
    homologyMap A' = (e : ℤ) • homologyMap A := by
  refine AddMonoidHom.ext fun s => ?_
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  show inducedHom _ _ _ _ = (e : ℤ) • inducedHom _ _ _ _
  rw [inducedHom_classOf (isChainHom_ofMatrix hA), inducedHom_classOf (isChainHom_ofMatrix hA'),
    ← map_zsmul, ← sub_eq_zero, ← map_sub, classOf_eq_zero_iff]
  have hz : ⇑z.1 ᵥ* N.differential = 0 := by
    rw [← coe_ofMatrix]
    exact congrArg _ z.2
  refine ⟨ofMatrix b z.1, DFunLike.coe_injective ?_⟩
  show ⇑(ofMatrix K.differential (ofMatrix b z.1)) =
    ⇑(ofMatrix A' z.1) - (e : ℤ) • ⇑(ofMatrix A z.1)
  rw [coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, h, vecMul_add, vecMul_add,
    ← vecMul_vecMul, hz, zero_vecMul, zero_add, vecMul_vecMul, Units.smul_def, vecMul_smul,
    add_sub_cancel_left]

theorem homologyMap_mul {B : Matrix K.Generator P.Generator ℤ}
    (hA : N.differential * A = A * K.differential) (hB : K.differential * B = B * P.differential) :
    homologyMap (A * B) = (homologyMap B).comp (homologyMap A) := by
  refine AddMonoidHom.ext fun s => ?_
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  have hAB : N.differential * (A * B) = A * B * P.differential := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]
  show inducedHom _ _ _ _ = inducedHom _ _ _ (inducedHom _ _ _ _)
  rw [inducedHom_classOf (isChainHom_ofMatrix hA), inducedHom_classOf (isChainHom_ofMatrix hB),
    inducedHom_classOf (isChainHom_ofMatrix hAB)]
  refine congrArg _ (Subtype.ext (DFunLike.coe_injective ?_))
  show ⇑(ofMatrix (A * B) z.1) = ⇑(ofMatrix B (ofMatrix A z.1))
  rw [coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, vecMul_vecMul]

theorem homologyMap_one : homologyMap (1 : Matrix N.Generator N.Generator ℤ) = .id _ := by
  refine AddMonoidHom.ext fun s => ?_
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  refine (inducedHom_classOf (isChainHom_ofMatrix (by rw [Matrix.mul_one, Matrix.one_mul]))
    z).trans (congrArg _ (Subtype.ext (DFunLike.coe_injective ?_)))
  exact (coe_ofMatrix _ _).trans (vecMul_one _)

end FloerSlice

namespace Bordism

variable {N K P : FloerSlice} {X X' : Bordism (fun _ : Unit => N) fun _ : Unit => K}
  {f f' : N.homology →+ K.homology}

/-- The map `f` or `-f` is induced by the numbers of solutions on the bordism. -/
def IsMap (X : Bordism (fun _ : Unit => N) fun _ : Unit => K) (f : N.homology →+ K.homology) :
    Prop :=
  ∃ (c : Entries (fun _ : Unit => N) fun _ : Unit => K) (e : ℤˣ),
    X.IsCount (fun _ => 0) (fun _ => 0) c ∧ f = (e : ℤ) • FloerSlice.homologyMap c.matrix

/-- **Bordisms induce maps.** -/
theorem exists_isMap (X : Bordism (fun _ : Unit => N) fun _ : Unit => K) : ∃ f, X.IsMap f := by
  obtain ⟨c, hc⟩ := X.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  exact ⟨_, c, 1, hc, rfl⟩

theorem IsMap.smul (h : X.IsMap f) (e : ℤˣ) : X.IsMap ((e : ℤ) • f) := by
  obtain ⟨c, e', hc, rfl⟩ := h
  exact ⟨c, e * e', hc, by rw [smul_smul, Units.val_mul]⟩

/-- **Isomorphic bordisms** induce the same map, up to the sign. -/
theorem IsIsomorphism.exists_eq_smul {j U} (h : X.IsIsomorphism X' j U) (hf : X.IsMap f)
    (hf' : X'.IsMap f') : ∃ e : ℤˣ, f' = (e : ℤ) • f := by
  obtain ⟨c, e, hc, rfl⟩ := hf
  obtain ⟨c', e', hc', rfl⟩ := hf'
  obtain ⟨e₁, b, hb⟩ := (h.isHomotopic hc hc').exists_matrix
  refine ⟨e' * e₁ * e, ?_⟩
  rw [FloerSlice.homologyMap_eq_smul hc.matrix_mul hc'.matrix_mul hb, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, mul_assoc (e' * e₁), Int.units_mul_self, mul_one]

theorem IsIsomorphism.isMap_iff {j U} (h : X.IsIsomorphism X' j U) : X.IsMap f ↔ X'.IsMap f := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨f', hf'⟩ := X'.exists_isMap
    obtain ⟨e, rfl⟩ := h.exists_eq_smul hf hf'
    simpa [smul_smul] using hf'.smul e
  · obtain ⟨f', hf'⟩ := X.exists_isMap
    obtain ⟨e, rfl⟩ := h.exists_eq_smul hf' hf
    exact hf'.smul e

/-- **Cylinders** induce the identity. -/
theorem IsCylinder.isMap {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (h : X.IsCylinder) :
    X.IsMap (.id _) := by
  obtain ⟨c, hc⟩ := X.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨e, b, hb⟩ := (h.isHomotopic hc).exists_matrix
  refine ⟨c, e, hc, ?_⟩
  rw [FloerSlice.homologyMap_eq_smul (A := 1) (by rw [Matrix.mul_one, Matrix.one_mul])
    hc.matrix_mul hb, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    FloerSlice.homologyMap_one]

section

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} [Unique ι] [Unique κ] {N : ι → 𝒮} {N' : κ → 𝒮}

/-- A bordism between two slices, with other names for its ends. -/
private def ofUnit (X : Bordism (fun _ : Unit => N default) fun _ : Unit => N' default) :
    Bordism N N' where
  Space := X.Space
  hasIndexStep := X.hasIndexStep
  frame := X.frame
  bundle := X.bundle
  incoming := uniqueElim (X.incoming ())
  outgoing := uniqueElim (X.outgoing ())
  source_incoming := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.source_incoming ())
  source_outgoing := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.source_outgoing ())
  agreesAlong_incoming := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.agreesAlong_incoming ())
  agreesAlong_outgoing := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.agreesAlong_outgoing ())
  isClosed_incoming := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.isClosed_incoming ())
  isClosed_outgoing := Unique.forall_iff.2 (by
    rw [uniqueElim_default]
    exact X.isClosed_outgoing ())
  disjoint := by
    have h := X.disjoint (i := .inl ()) (j := .inr ()) Sum.inl_ne_inr
    rintro (i | i) (j | j) hij
    · exact absurd (congrArg _ (Subsingleton.elim i j)) hij
    · obtain rfl := Unique.eq_default i
      obtain rfl := Unique.eq_default j
      exact h
    · obtain rfl := Unique.eq_default i
      obtain rfl := Unique.eq_default j
      exact h.symm
    · exact absurd (congrArg _ (Subsingleton.elim i j)) hij
  isCompact r hr := by
    have h1 {ι : Type} [Unique ι] (s : ι → Set X.Space) : ⋃ i, s i = s default := iSup_unique s
    have h := X.isCompact r hr
    rw [h1, h1] at h ⊢
    rw [uniqueElim_default, uniqueElim_default]
    exact h
  exists_mem_target U hU hne := by
    obtain ⟨y, hy, h⟩ := X.exists_mem_target U hU hne
    exact ⟨y, hy, h.imp (fun ⟨_, h⟩ => ⟨default, h⟩) fun ⟨_, h⟩ => ⟨default, h⟩⟩

/-- The numbers of solutions do not depend on the names of the ends. -/
private theorem IsCount.ofUnit {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism (fun _ : Unit => N default) fun _ : Unit => N' default}
    {c : Entries (fun _ : Unit => N default) fun _ : Unit => N' default}
    (h : X.IsCount (fun _ => 0) (fun _ => 0) c) :
    IsCount (X.ofUnit (N := N) (N' := N')) (fun _ => 0) (fun _ => 0) fun x y =>
      c (fun _ => x default) fun _ => y default :=
  IsCount.of_reindex (e := Equiv.ofUnique Unit ι) (e' := Equiv.ofUnique Unit κ) (r := fun _ => 0)
    (r' := fun _ => 0) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {U : Set M}

open SliceType

private theorem IsEmbedded.ofUnit
    {X : Bordism (fun _ : Unit => N default) fun _ : Unit => N' default}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    {a : OpenPartialHomeomorph X.Space M}
    (h : X.IsEmbedded F U (fun _ => e default) (fun _ => e' default) a) :
    IsEmbedded (X.ofUnit (N := N) (N' := N')) F U e e' a :=
  ⟨h.source_eq, h.target_eq, h.agreesAlong, Unique.forall_iff.2 (h.incoming ()),
    Unique.forall_iff.2 (h.outgoing ())⟩

end

local instance : Unique (Unit ⊕ Empty) := ⟨⟨.inl ()⟩, Sum.rec (fun _ => rfl) isEmptyElim⟩

local instance : Unique (Empty ⊕ Unit) := ⟨⟨.inr ()⟩, Sum.rec isEmptyElim fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {U V W : Set M}

/-- **Parts which are cut along a neck** induce the product of the maps.  The parts `U` and `V` meet
in the middle of the neck. -/
theorem IsEmbedded.isMap_comp {X : Bordism (fun _ : Unit => N) fun _ : Unit => P}
    {L : Bordism (fun _ : Unit => N) fun _ : Unit => K}
    {R : Bordism (fun _ : Unit => K) fun _ : Unit => P}
    {e : OpenPartialHomeomorph (ℝ × N.Space) M} {e' : OpenPartialHomeomorph (ℝ × P.Space) M}
    {c : OpenPartialHomeomorph (ℝ × K.Space) M} {a : OpenPartialHomeomorph X.Space M}
    {b : OpenPartialHomeomorph L.Space M} {b' : OpenPartialHomeomorph R.Space M}
    {g : K.homology →+ P.homology} (hX : X.IsEmbedded F W (fun _ => e) (fun _ => e') a)
    (hL : L.IsEmbedded F U (fun _ => e) (fun _ => lateEnd c) b)
    (hR : R.IsEmbedded F V (fun _ => earlyEnd c) (fun _ => e') b') (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hUV : Disjoint U V) (hW : W \ (U ∪ V) = range fun y => c (0, y))
    (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hc : K.bundle.cylinder.AgreesAlong F.toMetricBundle c) (hf : L.IsMap f) (hg : R.IsMap g) :
    X.IsMap (g.comp f) := by
  obtain ⟨x, s, hx, rfl⟩ := hf
  obtain ⟨y, t, hy, rfl⟩ := hg
  obtain ⟨z, hz⟩ := X.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  let X' : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => P) :=
    X.ofUnit
  let L' : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K) :=
    L.ofUnit
  let R' : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => P) noSlice) :=
    R.ofUnit
  have h1 := IsEmbedded.isComposite_of_subset (X := X') (L := L') (R := R')
    (e := Sum.rec (fun _ => e) isEmptyElim) (e' := Sum.rec isEmptyElim fun _ => e')
    (c := fun _ => c) (c' := isEmptyElim) hX.ofUnit hL.ofUnit hR.ofUnit hUW hVW hUV
    (hW.trans ((union_empty _).symm.trans (congrArg₂ _ (iUnion_const _).symm
      (iUnion_of_empty _).symm))) (fun _ => hcs)
    isEmptyElim (fun _ => hc) isEmptyElim (by
      rintro (i | i) (j | j) hij
      exacts [absurd rfl hij, j.elim, i.elim, i.elim])
  obtain ⟨u, h2⟩ := h1.exists_isCount_mul (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _) hx.ofUnit hy.ofUnit
  obtain ⟨v, (m : Matrix N.Generator P.Generator ℤ), hm⟩ :=
    ((isIsomorphism_refl _).isHomotopic h2 hz.ofUnit).exists_matrix
  have h3 : z.matrix =
      (v * u) • (x.matrix * y.matrix) + (N.differential * m + m * P.differential) := by
    refine hm.trans (congrArg (· + _) ?_)
    rw [mul_smul]
    refine congrArg (v • ·) (Matrix.ext fun i j => ?_)
    rfl
  have h4 : N.differential * (x.matrix * y.matrix) = x.matrix * y.matrix * P.differential := by
    rw [← Matrix.mul_assoc, hx.matrix_mul, Matrix.mul_assoc, hy.matrix_mul, Matrix.mul_assoc]
  refine ⟨z, t * s * (v * u), hz, ?_⟩
  rw [FloerSlice.homologyMap_eq_smul h4 hz.matrix_mul h3, FloerSlice.homologyMap_mul hx.matrix_mul
    hy.matrix_mul, smul_smul, ← Units.val_mul, mul_assoc (t * s), Int.units_mul_self, mul_one]
  refine AddMonoidHom.ext fun q => ?_
  show (t : ℤ) • FloerSlice.homologyMap y.matrix ((s : ℤ) • FloerSlice.homologyMap x.matrix q) = _
  rw [map_zsmul, smul_smul, ← Units.val_mul]
  rfl

end Bordism

end FurtherProofs.Orbifold
