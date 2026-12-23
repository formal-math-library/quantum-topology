/-
The toric code on the edges of the boundary plane, among the signed translations.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.ConeRays
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.PauliEmbedding
import Canon.Lemmas.FusionTheory.Examples

/-!
# The toric code on the boundary plane

The semion sites are qubits: one on each edge and two on each node. Those on the two kinds of
edges in the boundary plane act on the bits of the vertices and the plaquettes of the square
lattice as the operators of the toric code, with all the sites elsewhere independent. A ray
carries a string of either kind, which creates one charge and meets only the qubits of its tube.
The strings of two rays of one kind in a cone agree with products of local operators of that cone
on any finitely many bits, by closing them with an arc that avoids the south.

## Main definitions

* `FurtherTheory.WalkerWangExchange.toricFamily`: the qubits of the sites.
* `FurtherTheory.WalkerWangExchange.chargeString`: the strings of the two charges.
* `FurtherTheory.WalkerWangExchange.localPaulis`: the products over a set of lattice points.

## Main results

* `FurtherTheory.WalkerWangExchange.pairing_chargeString_eq_zero`: strings live in their tubes.
* `FurtherTheory.WalkerWangExchange.exists_local_approx`: two strings of a cone.
-/

open HigherFusion.WalkerWang

open scoped Classical

namespace FurtherTheory.WalkerWangExchange

/-- The number of qubits of a semion site. -/
def bitCount : Site → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- The qubits of all sites. -/
abbrev Qubit : Type := Σ s : Site, Fin (bitCount s)

/-- A semion site has two to the number of its qubits states. -/
theorem localDim_semion_eq (s : Site) : localDim FusionTheory.semion s = 2 ^ bitCount s := by
  cases s with
  | inl e => exact (Fintype.card_congr (Equiv.refl ℤˣ)).trans Fintype.card_units_int
  | inr x =>
    exact (Fintype.card_congr (Equiv.refl _)).trans (show Fintype.card
      (Σ a b c : ℤˣ, FusionTheory.semion.V a b c) = 4 by decide)

/-- The qubit of the edge eastwards from a point of the plane; it stores the bit of the vertex. -/
def vertexBit (p : ℤ × ℤ) : Qubit := ⟨Sum.inl (Sum.inl ((p.1, p.2, 0), 0)), (0 : Fin 1)⟩

/-- The qubit of the edge northwards from a point of the plane; it stores the bit of the
plaquette with that corner. -/
def plaqBit (p : ℤ × ℤ) : Qubit := ⟨Sum.inl (Sum.inl ((p.1, p.2, 0), 1)), (0 : Fin 1)⟩

/-- The vertices have different bits. -/
theorem vertexBit_injective : Function.Injective vertexBit := fun p p' h => by
  have := congrArg Sigma.fst h
  simp [vertexBit] at this
  exact Prod.ext this.1 this.2

/-- The plaquettes have different bits. -/
theorem plaqBit_injective : Function.Injective plaqBit := fun p p' h => by
  have := congrArg Sigma.fst h
  simp [plaqBit] at this
  exact Prod.ext this.1 this.2

/-- A vertex bit is no plaquette bit. -/
theorem vertexBit_ne_plaqBit (p p' : ℤ × ℤ) : vertexBit p ≠ plaqBit p' := fun h => by
  have := congrArg Sigma.fst h
  simp [vertexBit, plaqBit] at this

/-- The point of the bits of the plane. -/
theorem planePoint_bits (p : ℤ × ℤ) :
    planePoint (vertexBit p).1 = p ∧ planePoint (plaqBit p).1 = p := ⟨rfl, rfl⟩

/-- A qubit off the plane's edges. -/
def IsFree (q : Qubit) : Prop := (∀ p, q ≠ vertexBit p) ∧ ∀ p, q ≠ plaqBit p

/-- A qubit is one of the three kinds. -/
theorem qubit_cases (q : Qubit) :
    (∃ p, q = vertexBit p) ∨ (∃ p, q = plaqBit p) ∨ IsFree q := by
  by_cases h : ∃ p, q = vertexBit p
  · exact Or.inl h
  by_cases h' : ∃ p, q = plaqBit p
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨fun p e => h ⟨p, e⟩, fun p e => h' ⟨p, e⟩⟩)

/-- Values on the three kinds of qubits. -/
noncomputable def byKind {α : Type*} (a b : ℤ × ℤ → α) (c : Qubit → α) : Qubit → α :=
  Function.extend vertexBit a (Function.extend plaqBit b c)

/-- Its values. -/
theorem byKind_apply {α : Type*} (a b : ℤ × ℤ → α) (c : Qubit → α) :
    (∀ p, byKind a b c (vertexBit p) = a p) ∧ (∀ p, byKind a b c (plaqBit p) = b p) ∧
      ∀ q, IsFree q → byKind a b c q = c q := by
  refine ⟨fun p => vertexBit_injective.extend_apply _ _ p, fun p => ?_, fun q hq => ?_⟩
  · rw [byKind, Function.extend_apply' _ _ _ fun ⟨p', h⟩ => vertexBit_ne_plaqBit p' p h,
      plaqBit_injective.extend_apply]
  · rw [byKind, Function.extend_apply' _ _ _ fun ⟨p', h⟩ => hq.1 p' h.symm,
      Function.extend_apply' _ _ _ fun ⟨p', h⟩ => hq.2 p' h.symm]

/-- The bit of a vertex, alone. -/
noncomputable def vertexString (p : ℤ × ℤ) : Bits Qubit := Finsupp.single (vertexBit p) 1

/-- The bit of a plaquette, alone. -/
noncomputable def plaqString (p : ℤ × ℤ) : Bits Qubit := Finsupp.single (plaqBit p) 1

/-- The parity of chosen vertices. -/
noncomputable def onVertices (f : ℤ × ℤ → ZMod 2) : Bits Qubit →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (byKind f (fun _ => 0) fun _ => 0)

/-- The parity of chosen plaquettes. -/
noncomputable def onPlaquettes (f : ℤ × ℤ → ZMod 2) : Bits Qubit →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (byKind (fun _ => 0) f fun _ => 0)

/-- The bit of one qubit. -/
noncomputable def coordinate (q : Qubit) : Bits Qubit →ₗ[ZMod 2] ZMod 2 := Finsupp.lapply q

/-- Their values on single bits. -/
theorem onVertices_single (f : ℤ × ℤ → ZMod 2) :
    (∀ p, onVertices f (Finsupp.single (vertexBit p) 1) = f p) ∧
      (∀ p, onVertices f (Finsupp.single (plaqBit p) 1) = 0) ∧
      ∀ q, IsFree q → onVertices f (Finsupp.single q 1) = 0 := by
  simp [onVertices, (byKind_apply f (fun _ => (0 : ZMod 2)) fun _ => 0).1,
    (byKind_apply f (fun _ => (0 : ZMod 2)) fun _ => 0).2.1]
  exact fun q hq => (byKind_apply f (fun _ => (0 : ZMod 2)) fun _ => 0).2.2 q hq

/-- Their values on single bits. -/
theorem onPlaquettes_single (f : ℤ × ℤ → ZMod 2) :
    (∀ p, onPlaquettes f (Finsupp.single (vertexBit p) 1) = 0) ∧
      (∀ p, onPlaquettes f (Finsupp.single (plaqBit p) 1) = f p) ∧
      ∀ q, IsFree q → onPlaquettes f (Finsupp.single q 1) = 0 := by
  simp [onPlaquettes, (byKind_apply (fun _ => (0 : ZMod 2)) f fun _ => 0).1,
    (byKind_apply (fun _ => (0 : ZMod 2)) f fun _ => 0).2.1]
  exact fun q hq => (byKind_apply (fun _ => (0 : ZMod 2)) f fun _ => 0).2.2 q hq

@[simp]
theorem onVertices_vertexString (f : ℤ × ℤ → ZMod 2) (p) : onVertices f (vertexString p) = f p :=
  (onVertices_single f).1 p

@[simp]
theorem onVertices_plaqString (f : ℤ × ℤ → ZMod 2) (p) : onVertices f (plaqString p) = 0 :=
  (onVertices_single f).2.1 p

@[simp]
theorem onPlaquettes_vertexString (f : ℤ × ℤ → ZMod 2) (p) :
    onPlaquettes f (vertexString p) = 0 :=
  (onPlaquettes_single f).1 p

@[simp]
theorem onPlaquettes_plaqString (f : ℤ × ℤ → ZMod 2) (p) :
    onPlaquettes f (plaqString p) = f p :=
  (onPlaquettes_single f).2.1 p

/-- A free coordinate vanishes on the plane's bits. -/
theorem coordinate_strings {q : Qubit} (hq : IsFree q) (p : ℤ × ℤ) :
    coordinate q (vertexString p) = 0 ∧ coordinate q (plaqString p) = 0 :=
  ⟨Finsupp.single_eq_of_ne (hq.1 p), Finsupp.single_eq_of_ne (hq.2 p)⟩

/-- Functionals that agree on every single bit are equal. -/
theorem functional_ext {f g : Bits Qubit →ₗ[ZMod 2] ZMod 2}
    (hv : ∀ p, f (vertexString p) = g (vertexString p))
    (hp : ∀ p, f (plaqString p) = g (plaqString p))
    (hq : ∀ q, IsFree q → f (Finsupp.single q 1) = g (Finsupp.single q 1)) : f = g :=
  LinearMap.ext fun σ => functional_congr fun k _ => by
    rcases qubit_cases k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h
    exacts [hv p, hp p, hq k h]

/-- The first operator on the eastward edge: it creates two charges at its ends. -/
noncomputable def zEast (p : ℤ × ℤ) : Pauli Qubit :=
  (vertexString p + vertexString (p.1 + 1, p.2),
    onPlaquettes fun a => if a.1 = p.1 ∧ p.2 ≤ a.2 then 1 else 0)

/-- The first operator on the northward edge. -/
noncomputable def zNorth (p : ℤ × ℤ) : Pauli Qubit :=
  (vertexString p + vertexString (p.1, p.2 + 1), 0)

/-- The second operator on the eastward edge: it creates two fluxes beside it. -/
noncomputable def xEast (p : ℤ × ℤ) : Pauli Qubit :=
  (plaqString (p.1, p.2 - 1) + plaqString p, 0)

/-- The second operator on the northward edge. -/
noncomputable def xNorth (p : ℤ × ℤ) : Pauli Qubit :=
  (plaqString (p.1 - 1, p.2) + plaqString p,
    onVertices fun a => if a.1 = p.1 ∧ a.2 ≤ p.2 then 1 else 0)

/-- The first operator of a qubit. -/
noncomputable def zGen : Qubit → Pauli Qubit := byKind zEast zNorth fun q => (0, coordinate q)

/-- The second operator of a qubit. -/
noncomputable def xGen : Qubit → Pauli Qubit :=
  byKind xEast xNorth fun q => (Finsupp.single q 1, 0)

/-- The values of the first operators. -/
theorem zGen_apply : (∀ p, zGen (vertexBit p) = zEast p) ∧
    (∀ p, zGen (plaqBit p) = zNorth p) ∧ ∀ q, IsFree q → zGen q = (0, coordinate q) :=
  byKind_apply _ _ _

/-- The values of the second operators. -/
theorem xGen_apply : (∀ p, xGen (vertexBit p) = xEast p) ∧
    (∀ p, xGen (plaqBit p) = xNorth p) ∧ ∀ q, IsFree q → xGen q = (Finsupp.single q 1, 0) :=
  byKind_apply _ _ _

/-- The first operators commute. -/
theorem zGen_zGen (q q' : Qubit) : (zGen q).2 (zGen q').1 = 0 := by
  rcases qubit_cases q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h <;>
    rcases qubit_cases q' with ⟨p', rfl⟩ | ⟨p', rfl⟩ | h' <;>
    simp [zGen_apply.1, zGen_apply.2.1, zGen_apply.2.2, zEast, zNorth, coordinate_strings, *]

/-- The second operators commute. -/
theorem xGen_xGen (q q' : Qubit) : (xGen q).2 (xGen q').1 = 0 := by
  rcases qubit_cases q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h <;>
    rcases qubit_cases q' with ⟨p', rfl⟩ | ⟨p', rfl⟩ | h' <;>
    simp [xGen_apply.1, xGen_apply.2.1, xGen_apply.2.2, xEast, xNorth, onVertices_single, *]

/-- The two kinds anticommute exactly at one qubit. -/
theorem zGen_xGen (q q' : Qubit) :
    pairing (zGen q) (xGen q') = if q = q' then 1 else 0 := by
  rcases qubit_cases q with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ | h <;>
    rcases qubit_cases q' with ⟨⟨a', b'⟩, rfl⟩ | ⟨⟨a', b'⟩, rfl⟩ | h' <;>
    simp only [pairing, zGen_apply.1, zGen_apply.2.1, xGen_apply.1, xGen_apply.2.1]
  · simp only [vertexBit_injective.eq_iff, Prod.mk.injEq]
    simp [zEast, xEast]
    split_ifs <;> first | rfl | omega
  · rw [if_neg (vertexBit_ne_plaqBit _ _)]
    simp [zEast, xNorth]
    split_ifs <;> first | rfl | omega
  · rw [xGen_apply.2.2 _ h', if_neg (h'.1 _).symm]
    simp [zEast, onPlaquettes_single, h']
  · rw [if_neg (vertexBit_ne_plaqBit _ _).symm]
    simp [zNorth, xEast]
  · simp only [plaqBit_injective.eq_iff, Prod.mk.injEq]
    simp [zNorth, xNorth]
    split_ifs <;> first | rfl | omega
  · rw [xGen_apply.2.2 _ h', if_neg (h'.2 _).symm]
    simp [zNorth]
  · rw [zGen_apply.2.2 _ h, if_neg (h.1 _)]
    simp [xEast, coordinate_strings h]
  · rw [zGen_apply.2.2 _ h, if_neg (h.2 _)]
    simp [xNorth, coordinate_strings h]
  · rw [zGen_apply.2.2 _ h, xGen_apply.2.2 _ h']
    simp [coordinate, Finsupp.single_apply, eq_comm]

/-- The qubits of the sites as pairs of signed translations. -/
noncomputable def toricFamily : PauliFamily Qubit where
  z := zGen
  x := xGen
  z_z := zGen_zGen
  x_x := xGen_xGen
  z_x := zGen_xGen

/-- The products of the operators of the qubits over a set of lattice points. -/
noncomputable def localPaulis (S : Set (ℤ × ℤ)) : Submodule (ZMod 2) (Pauli Qubit) :=
  Submodule.span (ZMod 2) {P | ∃ q, planePoint q.1 ∈ S ∧ (P = zGen q ∨ P = xGen q)}

/-- The four operators of the edges at a point of the set. -/
theorem mem_localPaulis {S : Set (ℤ × ℤ)} {p : ℤ × ℤ} (h : p ∈ S) :
    zEast p ∈ localPaulis S ∧ zNorth p ∈ localPaulis S ∧ xEast p ∈ localPaulis S ∧
      xNorth p ∈ localPaulis S :=
  ⟨Submodule.subset_span ⟨vertexBit p, h, Or.inl (zGen_apply.1 p).symm⟩,
    Submodule.subset_span ⟨plaqBit p, h, Or.inl (zGen_apply.2.1 p).symm⟩,
    Submodule.subset_span ⟨vertexBit p, h, Or.inr (xGen_apply.1 p).symm⟩,
    Submodule.subset_span ⟨plaqBit p, h, Or.inr (xGen_apply.2.1 p).symm⟩⟩

/-- Twice a product is trivial. -/
theorem pauli_add_self (P : Pauli Qubit) : P + P = 0 := ZModModule.add_self P

/-- Twice a parity is zero. -/
theorem parity_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

/-- Every bit's sign is a product of operators at most one step away. -/
theorem coordinate_mem {S : Set (ℤ × ℤ)} (k : Qubit)
    (h : ∀ p, |p.1 - (planePoint k.1).1| ≤ 1 → |p.2 - (planePoint k.1).2| ≤ 1 → p ∈ S) :
    ((0 : Bits Qubit), coordinate k) ∈ localPaulis S := by
  rcases qubit_cases k with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ | hk
  · have hmem : ∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → (a + i, b + j) ∈ S := fun i j hi hj =>
      h _ (by simpa [(planePoint_bits (a, b)).1] using hi)
        (by simpa [(planePoint_bits (a, b)).1] using hj)
    have e : xEast (a, b) + xEast (a - 1, b) + (xNorth (a, b) + xNorth (a, b - 1)) =
        ((0 : Bits Qubit), coordinate (vertexBit (a, b))) := by
      refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
      · simp only [xEast, xNorth, Prod.fst_add]
        abel_nf
        simp [two_smul, bits_add_self]
      · simp [xEast, xNorth, coordinate, vertexString, onVertices_single, Finsupp.single_apply,
          vertexBit_injective.eq_iff, Prod.ext_iff]
        split_ifs <;> first | rfl | omega
      · simp [xEast, xNorth, coordinate, plaqString, onVertices_single,
          (vertexBit_ne_plaqBit _ _).symm]
      · simp [xEast, xNorth, coordinate, onVertices_single, hq, hq.1 (a, b)]
    rw [← e]
    exact add_mem
      (add_mem (mem_localPaulis (by simpa using hmem 0 0 (by simp) (by simp))).2.2.1
        (mem_localPaulis (by simpa [sub_eq_add_neg] using hmem (-1) 0 (by simp) (by simp))).2.2.1)
      (add_mem (mem_localPaulis (by simpa using hmem 0 0 (by simp) (by simp))).2.2.2
        (mem_localPaulis (by simpa [sub_eq_add_neg] using hmem 0 (-1) (by simp) (by simp))).2.2.2)
  · have hmem : ∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → (a + i, b + j) ∈ S := fun i j hi hj =>
      h _ (by simpa [(planePoint_bits (a, b)).2] using hi)
        (by simpa [(planePoint_bits (a, b)).2] using hj)
    have e : zEast (a, b) + zEast (a, b + 1) + (zNorth (a, b) + zNorth (a + 1, b)) =
        ((0 : Bits Qubit), coordinate (plaqBit (a, b))) := by
      refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
      · simp only [zEast, zNorth, Prod.fst_add]
        abel_nf
        simp [two_smul, bits_add_self]
      · simp [zEast, zNorth, coordinate, vertexString, onPlaquettes_single, vertexBit_ne_plaqBit]
      · simp [zEast, zNorth, coordinate, plaqString, onPlaquettes_single, Finsupp.single_apply,
          plaqBit_injective.eq_iff, Prod.ext_iff]
        split_ifs <;> first | rfl | omega
      · simp [zEast, zNorth, coordinate, onPlaquettes_single, hq, hq.2 (a, b)]
    rw [← e]
    exact add_mem
      (add_mem (mem_localPaulis (by simpa using hmem 0 0 (by simp) (by simp))).1
        (mem_localPaulis (by simpa using hmem 0 1 (by simp) (by simp))).1)
      (add_mem (mem_localPaulis (by simpa using hmem 0 0 (by simp) (by simp))).2.1
        (mem_localPaulis (by simpa using hmem 1 0 (by simp) (by simp))).2.1)
  · exact Submodule.subset_span ⟨k, h _ (by simp) (by simp), Or.inl (zGen_apply.2.2 k hk).symm⟩

/-- The string of a charge, or with `flux` of a flux, along a ray from its start. -/
noncomputable def chargeString (flux : Bool) (r : Ray) : Pauli Qubit :=
  if flux then (plaqString r.start, onVertices (belowParity r))
  else (vertexString r.start, onPlaquettes (aboveParity r))

/-- The parity of the charges, or with `flux` of the fluxes. -/
noncomputable def totalParity (flux : Bool) : Pauli Qubit :=
  (0, if flux then onPlaquettes fun _ => 1 else onVertices fun _ => 1)

/-- Strings of one kind commute, and each is an involution. -/
theorem chargeString_sameKind (flux : Bool) (r d : Ray) :
    (chargeString flux r).2 (chargeString flux d).1 = 0 := by
  cases flux <;> simp [chargeString]

/-- A string of a charge and one of a flux with disjoint tubes anticommute exactly when the
charge's direction comes first. -/
theorem pairing_chargeString (r d : Ray) (hdis : ∀ p, r.InTube p → ¬d.InTube p)
    (hne : r.angle ≠ d.angle) :
    pairing (chargeString false r) (chargeString true d) =
      if r.angle < d.angle then 1 else 0 := by
  rw [← crossing_parity r d hdis hne]
  simp [pairing, chargeString]

/-- The parities commute with the operators of all qubits. -/
theorem pairing_totalParity_gen (flux : Bool) (q : Qubit) :
    pairing (totalParity flux) (zGen q) = 0 ∧ pairing (totalParity flux) (xGen q) = 0 := by
  cases flux <;> rcases qubit_cases q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h <;>
    simp [pairing, totalParity, zGen_apply.1, zGen_apply.2.1, zGen_apply.2.2, xGen_apply.1,
      xGen_apply.2.1, xGen_apply.2.2, zEast, zNorth, xEast, xNorth, onVertices_single,
      onPlaquettes_single, parity_add_self, *]

/-- A string changes the parity of its kind. -/
theorem totalParity_chargeString (flux : Bool) (r : Ray) :
    (totalParity flux).2 (chargeString flux r).1 = 1 := by
  cases flux <;> simp [totalParity, chargeString]

/-- Between two consecutive columns of a ray the points at intermediate heights are in its tube. -/
theorem inTube_between (r : Ray) {a x y : ℤ} (h₀ : r.Forward a) (h₁ : r.Forward (a + 1 : ℤ))
    (hx : x = a ∨ x = a + 1) (hy : min (r.step a) (r.step (a + 1)) ≤ y)
    (hy' : y ≤ max (r.step a) (r.step (a + 1))) : r.InTube (x, y) := by
  have hlo : min (r.height a) (r.height ((a + 1 : ℤ) : ℝ)) - 1 ≤ y := by
    have h1 : ((min (r.step a) (r.step (a + 1)) : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
    have h2 := Int.sub_one_lt_floor (r.height a)
    have h3 := Int.sub_one_lt_floor (r.height ((a + 1 : ℤ) : ℝ))
    rw [Int.cast_min] at h1
    rcases min_le_iff.1 h1 with h | h <;> simp only [Ray.step] at h
    · linarith [min_le_left (r.height a) (r.height ((a + 1 : ℤ) : ℝ))]
    · linarith [min_le_right (r.height a) (r.height ((a + 1 : ℤ) : ℝ))]
  have hhi : (y : ℝ) ≤ max (r.height a) (r.height ((a + 1 : ℤ) : ℝ)) := by
    have h1 : (y : ℝ) ≤ ((max (r.step a) (r.step (a + 1)) : ℤ) : ℝ) := by exact_mod_cast hy'
    rw [Int.cast_max] at h1
    rcases le_max_iff.1 h1 with h | h <;> simp only [Ray.step] at h
    · exact le_max_of_le_left (h.trans (Int.floor_le _))
    · exact le_max_of_le_right (h.trans (Int.floor_le _))
  set t := max (min (r.height a) (r.height ((a + 1 : ℤ) : ℝ))) (y : ℝ) with ht
  have htmem : t ∈ Set.uIcc (r.height a) (r.height ((a + 1 : ℤ) : ℝ)) :=
    ⟨le_max_left _ _, max_le min_le_max hhi⟩
  obtain ⟨X, hX, hXt⟩ := intermediate_value_uIcc
    (f := r.height) (Continuous.continuousOn (by unfold Ray.height; fun_prop)) htmem
  rw [Set.uIcc_of_le (by push_cast; linarith)] at hX
  have hX₁ : (a : ℝ) ≤ X := hX.1
  have hX₂ : X ≤ (a : ℝ) + 1 := by have := hX.2; push_cast at this; linarith
  refine ⟨X, ⟨fun he => ?_, fun he => ?_⟩, ?_⟩
  · exact (h₀.1 he).trans hX₁
  · exact hX.2.trans (h₁.2 he)
  have e1 : |((x : ℤ) : ℝ) - X| ≤ 1 := by
    rw [abs_le]
    rcases hx with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have e2 : |(y : ℝ) - r.height X| ≤ 1 := by
    rw [hXt, abs_le]
    constructor
    · linarith [max_le (show min (r.height a) (r.height
        ((a + 1 : ℤ) : ℝ)) ≤ (y : ℝ) + 1 by linarith)
        (le_add_of_nonneg_right zero_le_one : (y : ℝ) ≤ (y : ℝ) + 1)]
    · linarith [le_max_right (min (r.height a) (r.height ((a + 1 : ℤ) : ℝ))) (y : ℝ)]
  exact le_trans (add_le_add e1 e2) (by norm_num)

/-- The lattice point below the line at a forward column is in the tube. -/
theorem inTube_step (r : Ray) {x : ℤ} (h : r.Forward x) : r.InTube (x, r.step x) := by
  refine ⟨x, h, ?_⟩
  have h1 := Int.floor_le (r.height x)
  have h2 := Int.sub_one_lt_floor (r.height x)
  simp only [sub_self, abs_zero, zero_add, Ray.step]
  rw [abs_le]
  constructor <;> linarith

/-- The forward columns. -/
theorem forward_int (r : Ray) (x : ℤ) :
    r.Forward x ↔ (r.East ∧ r.start.1 ≤ x) ∨ (¬r.East ∧ x ≤ r.start.1) := by
  by_cases he : r.East <;> simp [Ray.Forward, he]

/-- A string commutes with the operators of every qubit outside its tube. -/
theorem pairing_chargeString_eq_zero (flux : Bool) (r : Ray) (q : Qubit)
    (hq : ¬r.InTube (planePoint q.1)) :
    pairing (chargeString flux r) (zGen q) = 0 ∧
      pairing (chargeString flux r) (xGen q) = 0 := by
  rcases qubit_cases q with ⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩ | h
  · rw [(planePoint_bits (x, y)).1] at hq
    have hstep : r.Forward x → r.step x ≠ y := fun hf e => hq (e ▸ inTube_step r hf)
    cases flux <;> constructor <;>
      simp [pairing, chargeString, zGen_apply.1, xGen_apply.1, zEast, xEast]
    · simp only [aboveParity, inFirstColumns]
      by_cases hcol : (r.East ∧ r.start.1 ≤ x) ∨ (¬r.East ∧ x < r.start.1)
      · have hne := hstep ((forward_int r x).2 (hcol.imp_right fun h => ⟨h.1, h.2.le⟩))
        simp only [hcol, true_and]
        split_ifs <;> first | rfl | omega
      · simp [hcol]
    · simp only [belowParity, inSecondColumns]
      by_cases hmid : r.Forward x ∧ r.Forward (x + 1 : ℤ)
      · have hnb : y ≤ r.step x ↔ y ≤ r.step (x + 1) := by
          by_contra hne
          refine hq (inTube_between r hmid.1 hmid.2 (Or.inl rfl) ?_ ?_) <;>
            simp only [le_max_iff, min_le_iff] <;> omega
        have h1 := hstep hmid.1
        obtain ⟨hA, hB⟩ := hmid
        rw [forward_int] at hA hB
        by_cases he : r.East <;> simp [he, hnb] at hA hB ⊢
        all_goals
          by_cases hx : r.start.1 = x
          · subst hx
            rw [r.step_start] at hnb
            split_ifs <;> first | rfl | omega
          · split_ifs <;> first | rfl | omega
      · rw [forward_int, forward_int, not_and_or] at hmid
        by_cases he : r.East <;> simp [he] at hmid ⊢
        · by_cases hx : r.start.1 = x <;> split_ifs <;> first | rfl | omega
        · by_cases hx : r.start.1 = x
          · subst hx
            rw [r.step_start]
            split_ifs <;> first | rfl | omega
          · split_ifs <;> first | rfl | omega
  · rw [(planePoint_bits (x, y)).2] at hq
    cases flux <;> constructor <;>
      simp [pairing, chargeString, zGen_apply.2.1, xGen_apply.2.1, zNorth, xNorth]
    · simp only [aboveParity, inFirstColumns]
      by_cases hmid : r.Forward (x - 1 : ℤ) ∧ r.Forward x
      · have hnb : r.step (x - 1) ≤ y ↔ r.step x ≤ y := by
          by_contra hne
          have hx1 : x - 1 + 1 = x := by ring
          refine hq (inTube_between r hmid.1 (by rw [hx1]; exact hmid.2) (Or.inr hx1.symm) ?_ ?_)
            <;> rw [hx1] <;> simp only [le_max_iff, min_le_iff] <;> omega
        obtain ⟨hA, hB⟩ := hmid
        rw [forward_int] at hA hB
        by_cases he : r.East <;> simp [he, hnb] at hA hB ⊢
        all_goals
          by_cases hx : r.start.1 = x
          · subst hx
            rw [r.step_start] at hnb ⊢
            split_ifs <;> first | rfl | omega
          · split_ifs <;> first | rfl | omega
      · rw [forward_int, forward_int, not_and_or] at hmid
        by_cases he : r.East <;> simp [he] at hmid ⊢
        · by_cases hx : r.start.1 = x
          · subst hx
            rw [r.step_start]
            split_ifs <;> first | rfl | omega
          · split_ifs <;> first | rfl | omega
        · by_cases hx : r.start.1 = x <;> split_ifs <;> first | rfl | omega
    · simp only [belowParity, inSecondColumns]
      by_cases hcol : (r.East ∧ r.start.1 < x) ∨ (¬r.East ∧ x ≤ r.start.1)
      · have hne : r.step x ≠ y := fun e => hq (e ▸ inTube_step r
          ((forward_int r x).2 (hcol.imp_left fun h => ⟨h.1, h.2.le⟩)))
        simp only [hcol, true_and]
        split_ifs <;> first | rfl | omega
      · simp [hcol, parity_add_self]
  · cases flux <;>
      simp [pairing, chargeString, zGen_apply.2.2 q h, xGen_apply.2.2 q h, coordinate_strings h,
        onVertices_single, onPlaquettes_single, h]

/-- The string cut off to start in a later column. -/
noncomputable def tailString (flux : Bool) (r : Ray) (a : ℤ) : Pauli Qubit :=
  if flux then (plaqString (a, r.step a), onVertices fun q => (if r.East then 0 else 1) +
      if ((r.East ∧ a < q.1) ∨ (¬r.East ∧ q.1 ≤ a)) ∧ q.2 ≤ r.step q.1 then 1 else 0)
  else (vertexString (a, r.step a), onPlaquettes fun p =>
      if ((r.East ∧ a ≤ p.1) ∨ (¬r.East ∧ p.1 < a)) ∧ r.step p.1 ≤ p.2 then 1 else 0)

/-- From the first column it is the string. -/
theorem tailString_start (flux : Bool) (r : Ray) :
    tailString flux r r.start.1 = chargeString flux r := by
  cases flux <;> simp [tailString, chargeString, r.step_start] <;> congr 1 <;> funext p <;>
    simp [aboveParity, belowParity, inFirstColumns, inSecondColumns] <;> congr 1

/-- The translation of the two ends in one column, with no sign. -/
noncomputable def columnPath (flux : Bool) (x i j : ℤ) : Pauli Qubit :=
  if flux then (plaqString (x, i) + plaqString (x, j), 0)
  else (vertexString (x, i) + vertexString (x, j), 0)

/-- A path up a column is a product of the edges along it. -/
theorem columnPath_mem {S : Set (ℤ × ℤ)} (flux : Bool) (x i j : ℤ)
    (h : ∀ y, min i j ≤ y → y ≤ max i j → (x, y) ∈ S) :
    columnPath flux x i j ∈ localPaulis S := by
  suffices key : ∀ (n : ℕ) (i : ℤ), (∀ y, i ≤ y → y ≤ i + n → (x, y) ∈ S) →
      columnPath flux x i (i + n) ∈ localPaulis S by
    rcases le_total i j with hij | hij
    · obtain ⟨n, rfl⟩ := Int.le.dest hij
      exact key n i fun y h1 h2 => h y (by simp; omega) (by simp; omega)
    · obtain ⟨n, rfl⟩ := Int.le.dest hij
      have e : columnPath flux x (j + n) j = columnPath flux x j (j + n) := by
        cases flux <;> simp [columnPath, add_comm]
      rw [e]
      exact key n j fun y h1 h2 => h y (by simp; omega) (by simp; omega)
  intro n
  induction n with
  | zero =>
    intro i _
    convert Submodule.zero_mem (localPaulis S) using 1
    cases flux <;> simp [columnPath, bits_add_self]
  | succ n ih =>
    intro i hS
    have h1 := ih i fun y h₁ h₂ => hS y h₁ (by push_cast; omega)
    have h2 : columnPath flux x (i + n) (i + (n + 1 : ℕ)) ∈ localPaulis S := by
      cases flux
      · convert (mem_localPaulis (hS (i + n) (by omega) (by push_cast; omega))).2.1 using 1
        simp [columnPath, zNorth, add_assoc]
      · convert (mem_localPaulis (hS (i + (n + 1 : ℕ)) (by omega) le_rfl)).2.2.1 using 1
        simp [columnPath, xEast, ← add_assoc]
    convert add_mem h1 h2 using 1
    cases flux <;> refine Prod.ext ?_ (by simp [columnPath]) <;>
      simp only [columnPath, Bool.false_eq_true, if_false, if_true, Prod.fst_add] <;>
      abel_nf <;> simp [two_smul, bits_add_self]

/-- A path along a row. -/
noncomputable def rowPath (flux : Bool) (Y i j : ℤ) : Pauli Qubit :=
  if flux then (plaqString (i, Y) + plaqString (j, Y),
      onVertices fun q => if i < q.1 ∧ q.1 ≤ j ∧ q.2 ≤ Y then 1 else 0)
  else (vertexString (i, Y) + vertexString (j, Y),
      onPlaquettes fun p => if i ≤ p.1 ∧ p.1 < j ∧ Y ≤ p.2 then 1 else 0)

/-- A path along a row is a product of the edges along it. -/
theorem rowPath_mem {S : Set (ℤ × ℤ)} (flux : Bool) (Y i : ℤ) :
    ∀ n : ℕ, (∀ x, i ≤ x → x ≤ i + n → (x, Y) ∈ S) →
      rowPath flux Y i (i + n) ∈ localPaulis S
  | 0, _ => by
    convert Submodule.zero_mem (localPaulis S) using 1
    cases flux <;>
      refine Prod.ext (by simp [rowPath, bits_add_self]) (functional_ext (fun p => ?_) (fun p => ?_)
        fun q hq => ?_) <;> simp [rowPath, onVertices_single, onPlaquettes_single, *] <;>
      intros <;> omega
  | n + 1, hS => by
    have h1 := rowPath_mem flux Y i n fun x h₁ h₂ => hS x h₁ (by push_cast; omega)
    cases flux
    · convert add_mem h1
        (mem_localPaulis (hS (i + n) (by omega) (by push_cast; omega))).1 using 1
      refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
      · simp only [rowPath, zEast, Bool.false_eq_true, if_false, Prod.fst_add]
        rw [add_assoc, ← add_assoc (vertexString (i + n, Y)), bits_add_self, zero_add]
        push_cast
        rw [add_assoc]
      · simp [rowPath, zEast]
      · simp [rowPath, zEast]
        split_ifs <;> first | rfl | omega
      · simp [rowPath, zEast, onPlaquettes_single, hq]
    · convert add_mem h1
        (mem_localPaulis (hS (i + (n + 1 : ℕ)) (by omega) le_rfl)).2.2.2 using 1
      refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
      · simp only [rowPath, xNorth, if_true, Prod.fst_add]
        rw [show i + ((n + 1 : ℕ) : ℤ) - 1 = i + n by push_cast; ring]
        rw [add_assoc, ← add_assoc (plaqString (i + n, Y)), bits_add_self, zero_add]
      · simp [rowPath, xNorth]
        split_ifs <;> first | rfl | omega
      · simp [rowPath, xNorth]
      · simp [rowPath, xNorth, onVertices_single, hq]

/-- One step of a string is a product of the edges of its tube. -/
theorem tailString_succ {S : Set (ℤ × ℤ)} (flux : Bool) (r : Ray) {a : ℤ} (h₀ : r.Forward a)
    (h₁ : r.Forward (a + 1 : ℤ)) (hS : ∀ p, r.InTube p → p ∈ S) :
    tailString flux r a + tailString flux r (a + 1) ∈ localPaulis S := by
  cases flux
  · have h1 := (mem_localPaulis (hS _ (inTube_step r h₀))).1
    have h2 := columnPath_mem false (a + 1) (r.step a) (r.step (a + 1)) fun y hy hy' =>
      hS (a + 1, y) (inTube_between r h₀ h₁ (Or.inr rfl) hy hy')
    convert add_mem h1 h2 using 1
    refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
    · simp only [tailString, zEast, columnPath, Bool.false_eq_true, if_false, Prod.fst_add]
      rw [add_assoc, ← add_assoc (vertexString (a + 1, r.step a)), bits_add_self, zero_add]
    · simp [tailString, zEast, columnPath]
    · simp [tailString, zEast, columnPath]
      by_cases hx : p.1 = a
      · rw [hx]
        by_cases he : r.East <;> simp [he]
      · by_cases he : r.East <;> simp [he] <;> split_ifs <;> first | rfl | omega
    · simp [tailString, zEast, columnPath, onPlaquettes_single, hq]
  · have h1 := (mem_localPaulis (hS _ (inTube_step r h₁))).2.2.2
    have h2 := columnPath_mem true a (r.step a) (r.step (a + 1)) fun y hy hy' =>
      hS (a, y) (inTube_between r h₀ h₁ (Or.inl rfl) hy hy')
    convert add_mem h1 h2 using 1
    refine Prod.ext ?_ (functional_ext (fun p => ?_) (fun p => ?_) fun q hq => ?_)
    · simp only [tailString, xNorth, columnPath, if_true, Prod.fst_add, add_sub_cancel_right]
      calc plaqString (a, r.step a) + plaqString (a + 1, r.step (a + 1))
          = (plaqString (a, r.step (a + 1)) + plaqString (a, r.step (a + 1))) +
            (plaqString (a + 1, r.step (a + 1)) + plaqString (a, r.step a)) := by
            rw [bits_add_self, zero_add, add_comm]
        _ = _ := by abel
    · simp [tailString, xNorth, columnPath]
      by_cases hx : p.1 = a + 1
      · rw [hx]
        by_cases he : r.East <;> simp [he]
        all_goals split_ifs <;> rfl
      · by_cases he : r.East <;> simp [he] <;> split_ifs <;> first | rfl | omega
    · simp [tailString, xNorth, columnPath]
    · simp [tailString, xNorth, columnPath, onVertices_single, hq]

/-- A string is one starting in any forward column, up to the edges of its tube. -/
theorem chargeString_add_tail {S : Set (ℤ × ℤ)} (flux : Bool) (r : Ray)
    (hS : ∀ p, r.InTube p → p ∈ S) (a : ℤ) (ha : r.Forward a) :
    chargeString flux r + tailString flux r a ∈ localPaulis S := by
  rw [← tailString_start]
  have hkey : ∀ b c : ℤ, tailString flux r r.start.1 + tailString flux r b +
      (tailString flux r b + tailString flux r c) =
      tailString flux r r.start.1 + tailString flux r c := fun b c => by
    rw [add_assoc, ← add_assoc (tailString flux r b), pauli_add_self, zero_add]
  rw [forward_int] at ha
  rcases ha with ⟨he, ha⟩ | ⟨he, ha⟩
  · obtain ⟨n, rfl⟩ := Int.le.dest ha
    induction n with
    | zero => simp [pauli_add_self]
    | succ n ih =>
      rw [← hkey (r.start.1 + n)]
      refine add_mem (ih (by omega)) ?_
      rw [show r.start.1 + ((n + 1 : ℕ) : ℤ) = r.start.1 + n + 1 by push_cast; ring]
      exact tailString_succ flux r ((forward_int r _).2 (Or.inl ⟨he, by omega⟩))
        ((forward_int r _).2 (Or.inl ⟨he, by omega⟩)) hS
  · obtain ⟨n, hn⟩ := Int.le.dest ha
    induction n generalizing a with
    | zero =>
      obtain rfl : a = r.start.1 := by simpa using hn
      simp [pauli_add_self]
    | succ n ih =>
      rw [← hkey (a + 1)]
      refine add_mem (ih (a + 1) (by push_cast at hn; omega) (by push_cast at hn; omega)) ?_
      rw [add_comm (tailString flux r (a + 1))]
      exact tailString_succ flux r ((forward_int r _).2 (Or.inr ⟨he, ha⟩))
        ((forward_int r _).2 (Or.inr ⟨he, by push_cast at hn; omega⟩)) hS

/-- **Two strings of a cone.** Products of the edges in a cone have the translation of two
strings of one kind in it and agree with their functional on any finitely many bits. -/
theorem exists_local_approx (flux : Bool) (G : Cone south) {r r' : Ray} (hr : RayIn G r)
    (hr' : RayIn G r') (F : Finset Qubit) :
    ∃ P ∈ localPaulis {p | InCone G p},
      P.1 = (chargeString flux r + chargeString flux r').1 ∧
      ∀ k ∈ F, P.2 (Finsupp.single k 1) =
        (chargeString flux r + chargeString flux r').2 (Finsupp.single k 1) := by
  set S : Set (ℤ × ℤ) := {p | InCone G p} with hSdef
  wlog horder : r.East ∨ ¬r'.East generalizing r r' with H
  · push Not at horder
    obtain ⟨P, hP, h1, h2⟩ := H hr' hr (Or.inl horder.2)
    exact ⟨P, hP, by rw [h1, add_comm], fun k hk => by rw [h2 k hk, add_comm]⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ k ∈ F, ∀ p, (k = vertexBit p ∨ k = plaqBit p) →
      -N < p.1 ∧ p.1 < N ∧ -N < p.2 ∧ p.2 < N := by
    refine ⟨((F.sup fun k => max (planePoint k.1).1.natAbs (planePoint k.1).2.natAbs : ℕ) : ℤ) + 1,
      fun k hk p hp => ?_⟩
    have hle := Finset.le_sup (f := fun k : Qubit =>
      max (planePoint k.1).1.natAbs (planePoint k.1).2.natAbs) hk
    have e : planePoint k.1 = p := by rcases hp with rfl | rfl <;> rfl
    simp only [e] at hle ⊢
    omega
  -- a remainder that is invisible on the bits of `F` yields the approximation
  have finish : ∀ P ∈ localPaulis S,
      (P + (chargeString flux r + chargeString flux r')).1 = 0 →
      (∀ k ∈ F, (P + (chargeString flux r + chargeString flux r')).2 (Finsupp.single k 1) = 0) →
      ∃ P ∈ localPaulis S, P.1 = (chargeString flux r + chargeString flux r').1 ∧
        ∀ k ∈ F, P.2 (Finsupp.single k 1) =
          (chargeString flux r + chargeString flux r').2 (Finsupp.single k 1) := by
    intro P hP h1 h2
    refine ⟨P, hP, ?_, fun k hk => ?_⟩
    · rw [Prod.fst_add] at h1
      rw [← bits_add_cancel P.1 (chargeString flux r + chargeString flux r').1, h1, zero_add]
    · have := h2 k hk
      rw [Prod.snd_add, LinearMap.add_apply] at this
      exact CharTwo.add_eq_zero.1 this
  by_cases hsame : r.East ↔ r'.East
  · obtain ⟨M₀, hM₀⟩ := exists_column_mem G hr.start_lt hr.lt_finish hr'.start_lt hr'.lt_finish
      hsame
    set M : ℤ := M₀.natAbs + N.natAbs + r.start.1.natAbs + r'.start.1.natAbs + 1 with hM
    set a : ℤ := if r.East then M else -M with ha
    have hf : r.Forward a ∧ r'.Forward a := by
      rw [forward_int, forward_int, ha, ← hsame]
      by_cases he : r.East <;> simp [he] <;> omega
    have hcol : columnPath flux a (r.step a) (r'.step a) ∈ localPaulis S := by
      refine columnPath_mem flux a _ _ fun y hy hy' => hM₀ a y (fun he => ?_) (fun he => ?_) ?_ ?_
      · rw [ha, if_pos he]; omega
      · rw [ha, if_neg he]; omega
      · have h1 := Int.sub_one_lt_floor (r.height a)
        have h2 := Int.sub_one_lt_floor (r'.height a)
        have h3 : ((min (r.step a) (r'.step a) : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
        rw [Int.cast_min] at h3
        rcases min_le_iff.1 h3 with h | h <;> simp only [Ray.step] at h
        · linarith [min_le_left (r.height a) (r'.height a)]
        · linarith [min_le_right (r.height a) (r'.height a)]
      · have h1 := Int.floor_le (r.height a)
        have h2 := Int.floor_le (r'.height a)
        have h3 : (y : ℝ) ≤ ((max (r.step a) (r'.step a) : ℤ) : ℝ) := by exact_mod_cast hy'
        rw [Int.cast_max] at h3
        rcases le_max_iff.1 h3 with h | h <;> simp only [Ray.step] at h
        · linarith [le_max_left (r.height a) (r'.height a)]
        · linarith [le_max_right (r.height a) (r'.height a)]
    refine finish _ (add_mem (add_mem (chargeString_add_tail flux r (fun p hp => hr.inCone p hp) a
      hf.1) (chargeString_add_tail flux r' (fun p hp => hr'.inCone p hp) a hf.2)) hcol) ?_ ?_
    all_goals
      have hrest : chargeString flux r + tailString flux r a +
          (chargeString flux r' + tailString flux r' a) +
          columnPath flux a (r.step a) (r'.step a) +
          (chargeString flux r + chargeString flux r') =
          tailString flux r a + tailString flux r' a +
            columnPath flux a (r.step a) (r'.step a) := by
        calc _ = (chargeString flux r + chargeString flux r) +
              (chargeString flux r' + chargeString flux r') + (tailString flux r a +
              tailString flux r' a + columnPath flux a (r.step a) (r'.step a)) := by abel
          _ = _ := by rw [pauli_add_self, pauli_add_self, zero_add, zero_add]
      rw [hrest]
    · cases flux <;>
        simp only [tailString, columnPath, Bool.false_eq_true, if_false, if_true, Prod.fst_add] <;>
        exact bits_add_self _
    · intro k hk
      rcases qubit_cases k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h
      · have hb := hN _ hk p (Or.inl rfl)
        cases flux <;>
          simp [tailString, columnPath, onVertices_single, onPlaquettes_single]
        rw [ha]
        by_cases he : r.East <;> simp [he, ← hsame]
        all_goals split_ifs <;> first | rfl | omega
      · have hb := hN _ hk p (Or.inr rfl)
        cases flux <;>
          simp [tailString, columnPath, onVertices_single, onPlaquettes_single]
        rw [ha]
        by_cases he : r.East <;> simp [he, ← hsame]
        all_goals split_ifs <;> first | rfl | omega
      · cases flux <;>
          simp [tailString, columnPath, onVertices_single, onPlaquettes_single, h]
  · have he : r.East := by rcases horder with h | h <;> [exact h; skip]; tauto
    have he' : ¬r'.East := fun h => hsame (iff_of_true he h)
    have hn₁ : G.start < Real.pi / 2 := hr.start_lt.trans he
    have hn₂ : Real.pi / 2 < G.finish := lt_of_le_of_lt (not_lt.1 he') hr'.lt_finish
    obtain ⟨L₀, hL₀⟩ := exists_top_mem G hn₁ hn₂
    obtain ⟨L₁, hL₁⟩ := exists_nat_gt (|Real.tan r.angle| + |Real.tan r'.angle| + 1)
    set L : ℕ := max L₀ L₁ with hLdef
    have hLr : (|Real.tan r.angle| + |Real.tan r'.angle| + 1) < L :=
      hL₁.trans_le (by exact_mod_cast le_max_right L₀ L₁)
    have hb := Real.arctan_mem_Ioo (L : ℝ)
    have hpos : 0 < Real.arctan (L : ℝ) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_lt_arctan_iff.2
        (by linarith [abs_nonneg (Real.tan r.angle), abs_nonneg (Real.tan r'.angle)])
    have hs : south = -(Real.pi / 2) := rfl
    let up : Ray := ⟨(0, 0), Real.arctan L, hb.1, by linarith [hb.2, Real.pi_pos], hb.2.ne⟩
    let up' : Ray := ⟨(0, 0), Real.pi - Real.arctan L,
      (by linarith [hb.2, Real.pi_pos] : south < Real.pi - Real.arctan L),
      (by linarith [Real.pi_pos] : Real.pi - Real.arctan L < south + 2 * Real.pi),
      by linarith [hb.2]⟩
    have hupE : up.East := hb.2
    have hupE' : ¬up'.East := fun h => by
      have : Real.pi - Real.arctan L < Real.pi / 2 := h
      linarith [hb.2]
    have hu₁ : G.start < up.angle := by
      have h' : r.angle < Real.arctan L := by
        rw [← Real.arctan_tan r.south_lt he]
        exact Real.arctan_lt_arctan_iff.2
          (by linarith [le_abs_self (Real.tan r.angle), abs_nonneg (Real.tan r'.angle)])
      exact hr.start_lt.trans h'
    have hu₁' : up'.angle < G.finish := by
      have h₁ := lt_of_le_of_ne (not_lt.1 he') r'.ne_north.symm
      have h₂ : r'.angle < -(Real.pi / 2) + 2 * Real.pi := r'.lt_south
      have e := Real.arctan_tan (x := r'.angle - Real.pi) (by linarith) (by linarith)
      rw [Real.tan_sub_pi] at e
      have h' : -Real.arctan L < r'.angle - Real.pi := by
        rw [← e, ← Real.arctan_neg]
        exact Real.arctan_lt_arctan_iff.2
          (by linarith [neg_abs_le (Real.tan r'.angle), abs_nonneg (Real.tan r.angle)])
      have : Real.pi - Real.arctan L < r'.angle := by linarith
      exact this.trans hr'.lt_finish
    obtain ⟨M₁, hM₁⟩ := exists_column_mem G hr.start_lt hr.lt_finish hu₁
      (lt_trans hb.2 hn₂) (iff_of_true he hupE)
    obtain ⟨M₂, hM₂⟩ := exists_column_mem G hr'.start_lt hr'.lt_finish
      (by
        have : Real.pi / 2 < Real.pi - Real.arctan L := by linarith [hb.2]
        exact hn₁.trans this) hu₁' (iff_of_false he' hupE')
    obtain ⟨M₃, hM₃⟩ := hL₀ L (le_max_left _ _)
    set m : ℤ := M₁.natAbs + M₂.natAbs + M₃.natAbs + N.natAbs + r.start.1.natAbs +
      r'.start.1.natAbs + 1 with hm
    have hheight : up.height (m : ℝ) = ((L * m : ℤ) : ℝ) ∧
        up'.height ((-m : ℤ) : ℝ) = ((L * m : ℤ) : ℝ) := by
      simp [Ray.height, up, up', Real.tan_arctan, Real.tan_pi_sub]
    have hbetween : ∀ (q : Ray) (x : ℤ) (u : Ray), u.height x = ((L * m : ℤ) : ℝ) →
        ∀ y, min (q.step x) (L * m) ≤ y → y ≤ max (q.step x) (L * m) →
          min (q.height x) (u.height x) - 1 ≤ y ∧
            (y : ℝ) ≤ max (q.height x) (u.height x) + 1 := by
      intro q x u hu y hy hy'
      have h1 := Int.sub_one_lt_floor (q.height x)
      have h2 := Int.floor_le (q.height x)
      have h3 : ((min (q.step x) (L * m) : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
      have h4 : (y : ℝ) ≤ ((max (q.step x) (L * m) : ℤ) : ℝ) := by exact_mod_cast hy'
      rw [Int.cast_min] at h3
      rw [Int.cast_max] at h4
      rw [hu]
      constructor
      · rcases min_le_iff.1 h3 with h | h <;> (try simp only [Ray.step] at h)
        · linarith [min_le_left (q.height x) ((L * m : ℤ) : ℝ)]
        · linarith [min_le_right (q.height x) ((L * m : ℤ) : ℝ)]
      · rcases le_max_iff.1 h4 with h | h <;> (try simp only [Ray.step] at h)
        · linarith [le_max_left (q.height x) ((L * m : ℤ) : ℝ)]
        · linarith [le_max_right (q.height x) ((L * m : ℤ) : ℝ)]
    have hcol₁ : columnPath flux m (r.step m) (L * m) ∈ localPaulis S :=
      columnPath_mem flux m _ _ fun y hy hy' =>
        hM₁ m y (fun _ => by omega) (fun h => absurd he h)
          (hbetween r m up hheight.1 y hy hy').1 (hbetween r m up hheight.1 y hy hy').2
    have hcol₂ : columnPath flux (-m) (r'.step (-m)) (L * m) ∈ localPaulis S :=
      columnPath_mem flux (-m) _ _ fun y hy hy' =>
        hM₂ (-m) y (fun h => absurd h he') (fun _ => by omega)
          (hbetween r' (-m) up' hheight.2 y hy hy').1 (hbetween r' (-m) up' hheight.2 y hy hy').2
    have hrow : rowPath flux (L * m) (-m) m ∈ localPaulis S := by
      obtain ⟨n, hn⟩ := Int.le.dest (show -m ≤ m by omega)
      have := rowPath_mem (S := S) flux (L * m) (-m) n
        fun x h₁ h₂ => hM₃ m (by omega) x h₁ (by omega)
      rwa [hn] at this
    have hNL : N ≤ (L : ℤ) * m := by
      have h1 : (1 : ℤ) ≤ L := by
        have : (1 : ℝ) ≤ L := by
          linarith [abs_nonneg (Real.tan r.angle), abs_nonneg (Real.tan r'.angle)]
        exact_mod_cast this
      have h2 : N ≤ m := by omega
      have h3 : m ≤ (L : ℤ) * m := le_mul_of_one_le_left (by omega) h1
      omega
    have hf₁ : r.Forward m := (forward_int r m).2 (Or.inl ⟨he, by omega⟩)
    have hf₂ : r'.Forward (-m : ℤ) := (forward_int r' (-m)).2 (Or.inr ⟨he', by omega⟩)
    refine finish _ (add_mem (add_mem (chargeString_add_tail flux r (fun p hp => hr.inCone p hp) m
      hf₁) (chargeString_add_tail flux r' (fun p hp => hr'.inCone p hp) (-m) hf₂))
      (add_mem (add_mem hcol₁ hcol₂) hrow)) ?_ ?_
    all_goals
      have hrest : chargeString flux r + tailString flux r m +
          (chargeString flux r' + tailString flux r' (-m)) +
          (columnPath flux m (r.step m) (L * m) + columnPath flux (-m) (r'.step (-m)) (L * m) +
            rowPath flux (L * m) (-m) m) +
          (chargeString flux r + chargeString flux r') =
          tailString flux r m + tailString flux r' (-m) +
          (columnPath flux m (r.step m) (L * m) + columnPath flux (-m) (r'.step (-m)) (L * m) +
            rowPath flux (L * m) (-m) m) := by
        calc _ = (chargeString flux r + chargeString flux r) +
              (chargeString flux r' + chargeString flux r') + (tailString flux r m +
              tailString flux r' (-m) + (columnPath flux m (r.step m) (L * m) +
              columnPath flux (-m) (r'.step (-m)) (L * m) + rowPath flux (L * m) (-m) m)) := by abel
          _ = _ := by rw [pauli_add_self, pauli_add_self, zero_add, zero_add]
      rw [hrest]
    · cases flux <;>
        simp only [tailString, columnPath, rowPath, Bool.false_eq_true, if_false, if_true,
          Prod.fst_add] <;>
        abel_nf <;> simp [two_smul, bits_add_self]
    · intro k hk
      rcases qubit_cases k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | h
      · have hp := hN _ hk p (Or.inl rfl)
        cases flux <;>
          simp [tailString, columnPath, rowPath, onVertices_single, onPlaquettes_single, he, he']
        all_goals split_ifs <;> first | rfl | omega
      · have hp := hN _ hk p (Or.inr rfl)
        cases flux <;>
          simp [tailString, columnPath, rowPath, onVertices_single, onPlaquettes_single, he, he']
        all_goals split_ifs <;> first | rfl | omega
      · cases flux <;>
          simp [tailString, columnPath, rowPath, onVertices_single, onPlaquettes_single, h]

end FurtherTheory.WalkerWangExchange
