/-
Twisted bundles on the groupoid of a discrete group acting on a space.
-/
import Canon.KTheory.TwistedBundle

/-!
# Twistings of an action groupoid

Let `P` be a discrete group acting on the space `X`.  Freed and Moore twist the groupoid `X // P` by
two signs of its arrows and by a hermitian line bundle on the space of arrows with an associative
product.  The twisted bundles are those on which the lines act, and their triples with two
gradations generate the K-group.

## Main definitions

* `KTheory.GroupoidTwist P X`: the twistings of `X // P`.
* `KTheory.GroupoidTwist.TwistedBundle`, `KTheory.GroupoidTwist.Gradation`: the twisted bundles and
  their gradations.
* `KTheory.GroupoidTwist.K`: the K-group.
-/

noncomputable section

open Bundle

namespace KTheory

variable (P X : Type) [Group P] [TopologicalSpace X] [MulAction P X]

/-- A **twisting of the groupoid `X // P`**, for a discrete group `P` that acts on the space `X`:
homomorphisms `φ` and `c` to the signs and a `φ`-twisted extension.  The extension is a hermitian
line bundle `L` on the space of arrows with isometries `L_p ⊗ L_q → L_{pq}` for composable arrows,
linear in the first factor, `φ p`-linear in the second, and associative.  The line of the arrow
`p : x → p x` is the fibre over `x` of the bundle `line p` on `X`.

See more: Freed–Moore, Twisted equivariant matter, Definition 7.1 -/
structure GroupoidTwist where
  /-- The sign `φ`: `-1` on the arrows that act antilinearly. -/
  antilinearSign : P →* ℤˣ
  /-- The sign `c`: `-1` on the arrows that act oddly. -/
  paritySign : P →* ℤˣ
  /-- The lines. -/
  line : P → ComplexVectorBundle X
  /-- They are lines. -/
  finrank_line (p x) : Module.finrank ℂ ((line p).E x) = 1
  /-- The length of an element of a line, for the hermitian metric. -/
  norm (p) : TotalSpace ℂ (line p).E → ℝ
  /-- The metric is continuous. -/
  continuous_norm (p) : Continuous (norm p)
  /-- The length is homogeneous. -/
  norm_smul (p x) (z : ℂ) (a : (line p).E x) : norm p ⟨x, z • a⟩ = ‖z‖ * norm p ⟨x, a⟩
  /-- It is positive. -/
  norm_pos (p x) {a : (line p).E x} (ha : a ≠ 0) : 0 < norm p ⟨x, a⟩
  /-- The product of the lines of the arrows `q : x → y` and `p : y → p y`. -/
  mul {p q r : P} (h : r = p * q) {x y : X} (hy : y = q • x) :
    (line p).E y →ₗ[ℂ] (line q).E x →ₛₗ[signConj (antilinearSign p)] (line r).E x
  /-- The product is continuous. -/
  continuous_mul (p q) : Continuous fun w :
      {w : TotalSpace ℂ (line p).E × TotalSpace ℂ (line q).E // w.1.proj = q • w.2.proj} =>
    (⟨w.1.2.proj, mul rfl w.2 w.1.1.snd w.1.2.snd⟩ : TotalSpace ℂ (line (p * q)).E)
  /-- It is an isometry. -/
  norm_mul {p q r : P} (h : r = p * q) {x y : X} (hy : y = q • x) (a b) :
    norm r ⟨x, mul h hy a b⟩ = norm p ⟨y, a⟩ * norm q ⟨x, b⟩
  /-- It is associative. -/
  mul_assoc {p q r pq qr s : P} (hpq : pq = p * q) (hqr : qr = q * r) (h : s = pq * r)
    (h' : s = p * qr) {x y z : X} (hy : y = r • x) (hz : z = q • y) (hz' : z = qr • x) (a b d) :
    mul h hy (mul hpq hz a b) d = mul h' hz' a (mul hqr hy b d)

variable {P X}

namespace GroupoidTwist

variable (T : GroupoidTwist P X)

/-- A **twisted bundle** on the groupoid: a complex vector bundle `V` on the space with
isomorphisms `L_p ⊗ V_x → V_{p x}`, linear in the first factor and `φ p`-linear in the second, which
are compatible with the product of the lines.

See more: Freed–Moore, Twisted equivariant matter, Definition 7.23 -/
structure TwistedBundle where
  /-- The vector bundle. -/
  bundle : ComplexVectorBundle X
  /-- The action of the line of an arrow. -/
  op (p : P) {x y : X} (h : y = p • x) :
    (T.line p).E x →ₗ[ℂ] bundle.E x →ₛₗ[signConj (T.antilinearSign p)] bundle.E y
  /-- It is continuous. -/
  continuous_op (p) : Continuous fun w : TotalSpace ℂ ((T.line p).whitneySum bundle).E =>
    (⟨p • w.proj, op p rfl w.snd.1 w.snd.2⟩ : TotalSpace ℂ bundle.E)
  /-- It is an isomorphism. -/
  bijective_op (p) {x y : X} (h : y = p • x) {a : (T.line p).E x} (ha : a ≠ 0) :
    Function.Bijective (op p h a)
  /-- It is multiplicative. -/
  op_mul {p q r : P} (h : r = p * q) {x y z : X} (hy : y = q • x) (hz : z = p • y)
    (hz' : z = r • x) (a b v) : op r hz' (T.mul h hy a b) v = op p hz a (op q hy b v)

variable {T}

/-- A **gradation** of a twisted bundle: a continuous linear involution of the fibres which an arrow
`p` keeps or reverses by the sign `c p`.

See more: Freed–Moore, Twisted equivariant matter, Definition 7.23; Gomi, Freed–Moore K-theory,
Section 4 -/
structure Gradation (F : T.TwistedBundle) where
  /-- The involution. -/
  toFun (x) : F.bundle.E x →ₗ[ℂ] F.bundle.E x
  /-- Its square is the identity. -/
  toFun_toFun (x v) : toFun x (toFun x v) = v
  /-- It is continuous. -/
  continuous_toFun : Continuous fun w : TotalSpace ℂ F.bundle.E =>
    (⟨w.proj, toFun w.proj w.snd⟩ : TotalSpace ℂ F.bundle.E)
  /-- Its parity. -/
  op_toFun (p) {x y : X} (h : y = p • x) (a : (T.line p).E x) (v) :
    F.op p h a (toFun x v) = ((T.paritySign p : ℤ) : ℂ) • toFun y (F.op p h a v)

variable (T) in
/-- A twisted bundle with two gradations.

See more: Gomi, Freed–Moore K-theory, Section 4 -/
structure Triple where
  /-- The twisted bundle. -/
  toTwistedBundle : T.TwistedBundle
  /-- The first gradation. -/
  first : Gradation toTwistedBundle
  /-- The second gradation. -/
  second : Gradation toTwistedBundle

namespace Triple

/-- `P` is a direct sum of `Q` and `R`, with both gradations. -/
def IsDirectSum (P Q R : T.Triple) : Prop :=
  ∃ f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
      Q.toTwistedBundle.bundle.E x × R.toTwistedBundle.bundle.E x,
    Continuous (fun w : TotalSpace ℂ P.toTwistedBundle.bundle.E => (⟨w.proj, f w.proj w.snd⟩ :
      TotalSpace ℂ (Q.toTwistedBundle.bundle.whitneySum R.toTwistedBundle.bundle).E)) ∧
    Continuous (fun w : TotalSpace ℂ
        (Q.toTwistedBundle.bundle.whitneySum R.toTwistedBundle.bundle).E =>
      (⟨w.proj, (f w.proj).symm w.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
    (∀ p {x y : X} (h : y = p • x) (a v), f y (P.toTwistedBundle.op p h a v) =
      (Q.toTwistedBundle.op p h a (f x v).1, R.toTwistedBundle.op p h a (f x v).2)) ∧
    (∀ x v, f x (P.first.toFun x v) = (Q.first.toFun x (f x v).1, R.first.toFun x (f x v).2)) ∧
    ∀ x v, f x (P.second.toFun x v) = (Q.second.toFun x (f x v).1, R.second.toFun x (f x v).2)

/-- A continuous path of gradations leads from the first gradation to the second. -/
def Homotopic (P : T.Triple) : Prop :=
  ∃ a : unitInterval → Gradation P.toTwistedBundle,
    Continuous (fun w : unitInterval × TotalSpace ℂ P.toTwistedBundle.bundle.E =>
      (⟨w.2.proj, (a w.1).toFun w.2.proj w.2.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
    a 0 = P.first ∧ a 1 = P.second

end Triple

variable (T)

/-- The relations of the K-group: direct sums are sums, and a triple with homotopic gradations is
zero. -/
def relations : AddSubgroup (FreeAbelianGroup T.Triple) :=
  AddSubgroup.closure
    ({a | ∃ P Q R : T.Triple, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : T.Triple, P.Homotopic ∧ a = .of P})

/-- The **twisted K-group** of the groupoid in degree zero, for a finite group `P` and a compact
space `X`.

See more: Gomi, Freed–Moore K-theory, Section 4 -/
def K : Type 1 :=
  FreeAbelianGroup T.Triple ⧸ T.relations

instance : AddCommGroup T.K :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup T.Triple ⧸ T.relations))

variable {T}

/-- The class of a triple. -/
def K.mk (P : T.Triple) : T.K :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

/-- The homomorphism induced by an additive function of triples that vanishes on triples with
homotopic gradations. -/
def K.liftHom {G : Type*} [AddCommGroup G] (f : T.Triple → G)
    (hsum : ∀ P Q R : T.Triple, P.IsDirectSum Q R → f P = f Q + f R)
    (hhom : ∀ P : T.Triple, P.Homotopic → f P = 0) : T.K →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [relations, AddSubgroup.closure_le]
    rintro a (⟨P, Q, R, h, rfl⟩ | ⟨P, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hsum P Q R h]
    · simp [AddMonoidHom.mem_ker, hhom P h])

/-- The induced homomorphism on a class. -/
lemma K.liftHom_mk {G : Type*} [AddCommGroup G] (f : T.Triple → G) (hsum) (hhom) (P : T.Triple) :
    K.liftHom f hsum hhom (K.mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

/-- Homomorphisms out of the group agree if they agree on classes. -/
lemma K.hom_ext {G : Type*} [AddCommGroup G] {f g : T.K →+ G} (h : ∀ P, f (mk P) = g (mk P)) :
    f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- A direct sum has the sum of the classes. -/
lemma K.mk_of_isDirectSum {P Q R : T.Triple} (h : P.IsDirectSum Q R) : mk P = mk Q + mk R := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) :
      FreeAbelianGroup T.Triple ⧸ T.relations) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inl ⟨P, Q, R, h, rfl⟩))
  rw [← sub_eq_zero, ← sub_sub]
  exact h0

/-- A triple with homotopic gradations has the class zero. -/
lemma K.mk_eq_zero {P : T.Triple} (h : P.Homotopic) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

end GroupoidTwist

end KTheory

end
