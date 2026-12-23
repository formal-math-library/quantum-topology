/-
Natural labels of flat bundles from natural sets of points of groups.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FurtherProofs.UniversalPairing.ClosedLabels

/-!
# Natural sets of points of groups

Let every group have a set of coloured points, and let isomorphisms of groups carry points to
points.  Then a group acts on its points through its inner automorphisms.  The fundamental groups of
a space at all its base points give sets of points, which the paths identify.  An equivariant map of
these points to a finite `G`-set over a flat `G`-bundle is a point of the bundle in the sense of
`UniversalPairing.ClosedLabelling`.  If every group also has sets of pieces of some kinds, such as
the isomorphisms of a given group with subgroups, which carry elements of the group and points, then
the sum over all pieces of a function of their holonomies and of the values of the map is a natural
label.

## Main definitions

* `UniversalPairing.GroupSet`: natural sets, and `UniversalPairing.GroupPoints C`: with colours.
* `UniversalPairing.GroupPoints.SpaceMap`: equivariant maps over a flat bundle.
* `UniversalPairing.GroupPieces W O Q`: natural sets of pieces.
* `UniversalPairing.closedLabelling`: the natural labels.

## Main results

* `UniversalPairing.GroupPoints.SpaceMap.ext_of_basePoint` and
  `UniversalPairing.GroupPoints.SpaceMap.exists_toFun_eq`: an equivariant map on a connected space
  is an equivariant map at one base point.
-/

open Function CategoryTheory FundamentalGroup BordismB

noncomputable section

namespace UniversalPairing

section Paths

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism gives isomorphisms of the fundamental groups. -/
def homeomorphEquiv (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, Y)) x)
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      e.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _)

/-- A homeomorphism commutes with the change of the base point along a path. -/
theorem path_trans_homeomorphEquiv (e : X ≃ₜ Y) {x y : X} (p : Path x y) :
    (fundamentalGroupMulEquivOfPath p).trans (homeomorphEquiv e y) =
      (homeomorphEquiv e x).trans (fundamentalGroupMulEquivOfPath (p.map e.continuous)) :=
  MulEquiv.ext fun g => (FundamentalGroupoid.map (e : C(X, Y))).map_conj _ g

theorem mulEquivOfPath_refl (x : X) :
    fundamentalGroupMulEquivOfPath (Path.refl x) = .refl (FundamentalGroup X x) :=
  MulEquiv.ext fun g => Iso.refl_conj g

theorem mulEquivOfPath_trans {x y z : X} (p : Path x y) (q : Path y z) :
    fundamentalGroupMulEquivOfPath (p.trans q) =
      (fundamentalGroupMulEquivOfPath p).trans (fundamentalGroupMulEquivOfPath q) := by
  have h : (Groupoid.isoEquivHom _ _).symm (FundamentalGroupoid.fromPath (.mk (p.trans q))) =
      (Groupoid.isoEquivHom _ _).symm (FundamentalGroupoid.fromPath (.mk p)) ≪≫
        (Groupoid.isoEquivHom _ _).symm (FundamentalGroupoid.fromPath (.mk q)) := Iso.ext rfl
  exact MulEquiv.ext fun g => (congrArg (fun i => Iso.conj i g) h).trans (Iso.trans_conj _ _ g)

theorem mulEquivOfPath_congr {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q :=
  congrArg (fun r : Path.Homotopic.Quotient x y => ((Groupoid.isoEquivHom
    (FundamentalGroupoid.mk x) (.mk y)).symm r).conj) (Quotient.sound h)

/-- Along a closed path the change of the base point is conjugation. -/
theorem mulEquivOfPath_self {x : X} (p : Path x x) : fundamentalGroupMulEquivOfPath p =
    MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) :=
  MulEquiv.ext fun _ => rfl

/-- The holonomies at the ends of a path are conjugate by the transport of the path. -/
theorem holonomyHom_mulEquivOfPath {G : Type*} [Group G] (ρ : PathTransport X G) {x y : X}
    (p : Path x y) (c : FundamentalGroup X x) :
    ρ.holonomyHom y (fundamentalGroupMulEquivOfPath p c) =
      (ρ.toFun p)⁻¹ * ρ.holonomyHom x c * (ρ.toFun p)⁻¹⁻¹ := by
  induction c using Quotient.inductionOn with
  | _ γ =>
    change (ρ.toFun (p.symm.trans (γ.trans p)))⁻¹ = (ρ.toFun p)⁻¹ * (ρ.toFun γ)⁻¹ * _
    rw [ρ.map_trans, ρ.map_trans, ρ.toFun_symm]
    group

end Paths

/-- **Natural sets of groups**: every group has a set, and isomorphisms of groups act. -/
structure GroupSet where
  /-- The set of a group. -/
  Pt (Γ : Type) [Group Γ] : Type
  /-- The image under an isomorphism. -/
  map {Γ Γ' : Type} [Group Γ] [Group Γ'] : (Γ ≃* Γ') → Pt Γ → Pt Γ'
  map_refl {Γ : Type} [Group Γ] (w : Pt Γ) : map (.refl Γ) w = w
  map_trans {Γ Γ' Γ'' : Type} [Group Γ] [Group Γ'] [Group Γ''] (e : Γ ≃* Γ') (e' : Γ' ≃* Γ'')
    (w : Pt Γ) : map (e.trans e') w = map e' (map e w)

/-- The bijection of the sets of isomorphic groups. -/
def GroupSet.equiv (W : GroupSet) {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    W.Pt Γ ≃ W.Pt Γ' where
  toFun := W.map e
  invFun := W.map e.symm
  left_inv w := by rw [← W.map_trans, MulEquiv.self_trans_symm, W.map_refl]
  right_inv w := by rw [← W.map_trans, MulEquiv.symm_trans_self, W.map_refl]

/-- **Natural sets of points** with colours in `C`. -/
structure GroupPoints (C : Type) extends GroupSet where
  /-- The colour of a point. -/
  col {Γ : Type} [Group Γ] : Pt Γ → C
  col_map {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (w : Pt Γ) : col (map e w) = col w

namespace GroupPoints

variable {C : Type} (W : GroupPoints C)

variable {G E : Type} [Group G] [MulAction G E] {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The equivariant maps of the points of the fundamental groups of a space, at all base points, to
a coloured `G`-set `E`, over a flat `G`-bundle. -/
structure SpaceMap (c : E → C) (ρ : PathTransport X G) where
  /-- The map at a base point. -/
  toFun (x : X) : W.Pt (FundamentalGroup X x) → E
  map_path {x y : X} (p : Path x y) (w : W.Pt (FundamentalGroup X x)) :
    toFun y (W.map (fundamentalGroupMulEquivOfPath p) w) = (ρ.toFun p)⁻¹ • toFun x w
  col_apply (x : X) (w : W.Pt (FundamentalGroup X x)) : c (toFun x w) = W.col w

namespace SpaceMap

variable {W} {c : E → C} {ρ : PathTransport X G}

theorem ext {f g : W.SpaceMap c ρ} (h : ∀ x w, f.toFun x w = g.toFun x w) : f = g := by
  cases f
  cases g
  exact SpaceMap.mk.injEq .. |>.mpr (funext fun x => funext (h x))

/-- The equivariant map over an isomorphic bundle. -/
def gauge (hc : ∀ (g : G) e, c (g • e) = c e) (k : X → G) (f : W.SpaceMap c ρ) :
    W.SpaceMap c (ρ.gauge k) where
  toFun x w := (k x)⁻¹ • f.toFun x w
  map_path p w := by
    rw [f.map_path, PathTransport.gauge_toFun, smul_smul, smul_smul]
    congr 1
    group
  col_apply x w := (hc _ _).trans (f.col_apply x w)

/-- The equivariant maps over isomorphic bundles correspond. -/
def gaugeEquiv (hc : ∀ (g : G) e, c (g • e) = c e) (ρ : PathTransport X G) (k : X → G) :
    W.SpaceMap c ρ ≃ W.SpaceMap c (ρ.gauge k) where
  toFun := gauge hc k
  invFun f :=
    { toFun x w := k x • f.toFun x w
      map_path p w := by
        rw [f.map_path, PathTransport.gauge_toFun, smul_smul, smul_smul]
        congr 1
        group
      col_apply x w := (hc _ _).trans (f.col_apply x w) }
  left_inv f := ext fun x w => smul_inv_smul _ _
  right_inv f := ext fun x w => inv_smul_smul _ _

/-- The equivariant map on a homeomorphic space. -/
def comap (e : X ≃ₜ Y) {ρ : PathTransport Y G} (f : W.SpaceMap c ρ) :
    W.SpaceMap c (ρ.comap (e : C(X, Y))) where
  toFun x w := f.toFun (e x) (W.map (homeomorphEquiv e x) w)
  map_path p w := by
    rw [← W.map_trans, path_trans_homeomorphEquiv, W.map_trans, f.map_path]
    rfl
  col_apply x w := (f.col_apply _ _).trans (W.col_map _ _)

/-- Every equivariant map on a homeomorphic space comes from one. -/
theorem bijective_comap (e : X ≃ₜ Y) (ρ : PathTransport Y G) :
    Bijective (comap e : W.SpaceMap c ρ → W.SpaceMap c (ρ.comap (e : C(X, Y)))) := by
  refine ⟨fun f g h => ext fun y w => ?_, fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨w, rfl⟩ := (W.equiv (homeomorphEquiv e x)).surjective w
    exact congrArg (fun f => f.toFun x w) h
  · let f : ∀ y, W.Pt (FundamentalGroup Y y) → E :=
      Equiv.piCongrLeft (fun y => W.Pt (FundamentalGroup Y y) → E) e.toEquiv fun x w =>
        g.toFun x ((W.equiv (homeomorphEquiv e x)).symm w)
    have hf : ∀ x w, f (e x) (W.map (homeomorphEquiv e x) w) = g.toFun x w := fun x w => by
      have h := congrFun (Equiv.piCongrLeft_apply_apply
        (fun y => W.Pt (FundamentalGroup Y y) → E) e.toEquiv (fun x w =>
          g.toFun x ((W.equiv (homeomorphEquiv e x)).symm w)) x) (W.map (homeomorphEquiv e x) w)
      refine h.trans (congrArg _ ?_)
      exact (W.equiv (homeomorphEquiv e x)).symm_apply_apply w
    refine ⟨⟨f, fun {y y'} p w => ?_, fun y w => ?_⟩, ext hf⟩
    · obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨x', rfl⟩ := e.surjective y'
      obtain ⟨w, rfl⟩ := (W.equiv (homeomorphEquiv e x)).surjective w
      obtain ⟨q, rfl⟩ : ∃ q : Path x x', q.map e.continuous = p :=
        ⟨(p.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x').symm,
          Path.ext (funext fun t => e.apply_symm_apply (p t))⟩
      change f _ (W.map _ (W.map (homeomorphEquiv e x) w)) = _ • f _ (W.map _ w)
      rw [← W.map_trans, ← path_trans_homeomorphEquiv, W.map_trans, hf, hf, g.map_path]
      rfl
    · obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨w, rfl⟩ := (W.equiv (homeomorphEquiv e x)).surjective w
      change c (f _ (W.map _ w)) = W.col (W.map _ w)
      rw [hf, W.col_map, g.col_apply]

section BasePoint

variable [PathConnectedSpace X] (x₀ : X)

/-- An equivariant map on a connected space is determined by its values at one base point. -/
theorem ext_of_basePoint {f g : W.SpaceMap c ρ} (h : f.toFun x₀ = g.toFun x₀) : f = g :=
  ext fun x w => by
    let p := PathConnectedSpace.somePath x₀ x
    obtain ⟨w, rfl⟩ := (W.equiv (fundamentalGroupMulEquivOfPath p)).surjective w
    exact (f.map_path p w).trans ((congrArg _ (congrFun h w)).trans (g.map_path p w).symm)

/-- Every map at one base point of a connected space that is equivariant for the holonomy belongs to
an equivariant map of the space. -/
theorem exists_toFun_eq (f₀ : W.Pt (FundamentalGroup X x₀) → E)
    (hf : ∀ g w, f₀ (W.map (MulAut.conj g) w) = ρ.holonomyHom x₀ g • f₀ w)
    (hcol : ∀ w, c (f₀ w) = W.col w) (hc : ∀ (g : G) e, c (g • e) = c e) :
    ∃ f : W.SpaceMap c ρ, f.toFun x₀ = f₀ := by
  -- transport along any path gives the same map
  have key : ∀ {x} (p q : Path x₀ x) (w v : W.Pt (FundamentalGroup X x₀)),
      W.map (fundamentalGroupMulEquivOfPath p) w = W.map (fundamentalGroupMulEquivOfPath q) v →
        (ρ.toFun p)⁻¹ • f₀ w = (ρ.toFun q)⁻¹ • f₀ v := fun {x} p q w v h => by
    have h1 : W.map (fundamentalGroupMulEquivOfPath (p.trans q.symm)) w = v := by
      refine (W.equiv (fundamentalGroupMulEquivOfPath q)).injective (Eq.trans ?_ h)
      change W.map _ (W.map _ w) = _
      rw [← W.map_trans, ← mulEquivOfPath_trans]
      refine congrArg (fun i => W.map i w) (mulEquivOfPath_congr ?_)
      have h2 : ((p.trans q.symm).trans q).Homotopic (p.trans (q.symm.trans q)) :=
        ⟨Path.Homotopy.transAssoc p q.symm q⟩
      exact (h2.trans ((Path.Homotopic.refl p).hcomp
        ⟨(Path.Homotopy.reflSymmTrans q).symm⟩)).trans ⟨Path.Homotopy.transRefl p⟩
    rw [← h1, mulEquivOfPath_self, hf, PathTransport.holonomyHom_mk, ρ.map_trans, ρ.toFun_symm,
      smul_smul]
    congr 1
    group
  let p : ∀ x, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  let f : ∀ x, W.Pt (FundamentalGroup X x) → E := fun x w =>
    (ρ.toFun (p x))⁻¹ • f₀ ((W.equiv (fundamentalGroupMulEquivOfPath (p x))).symm w)
  have hf' : ∀ {x} (q : Path x₀ x) w, f x (W.map (fundamentalGroupMulEquivOfPath q) w) =
      (ρ.toFun q)⁻¹ • f₀ w := fun {x} q w =>
    key (p x) q _ w ((W.equiv (fundamentalGroupMulEquivOfPath (p x))).apply_symm_apply _)
  refine ⟨⟨f, fun {x y} q w => ?_, fun x w => ?_⟩, funext fun w => ?_⟩
  · obtain ⟨w, rfl⟩ := (W.equiv (fundamentalGroupMulEquivOfPath (p x))).surjective w
    change f y (W.map _ (W.map _ w)) = _ • f x (W.map _ w)
    rw [← W.map_trans, ← mulEquivOfPath_trans, hf', hf', ρ.map_trans, smul_smul, mul_inv_rev]
  · exact (hc _ _).trans ((hcol _).trans (W.col_map _ _))
  · refine Eq.trans ?_ ((hf' (Path.refl x₀) w).trans ?_)
    · rw [mulEquivOfPath_refl, W.map_refl]
    · rw [ρ.map_refl, inv_one, one_smul]

end BasePoint

end SpaceMap

end GroupPoints

/-- **Natural sets of pieces**: each piece carries elements of the group and points. -/
structure GroupPieces {C : Type} (W : GroupPoints C) (O Q : Type) extends GroupSet where
  /-- The points at a piece. -/
  op (o : O) {Γ : Type} [Group Γ] : Pt Γ → W.Pt Γ
  /-- The elements of the group that belong to a piece. -/
  val (q : Q) {Γ : Type} [Group Γ] : Pt Γ → Γ
  op_map (o : O) {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (a : Pt Γ) :
    op o (map e a) = W.map e (op o a)
  val_map (q : Q) {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (a : Pt Γ) :
    val q (map e a) = e (val q a)

/-- A function of the holonomies of a piece and of the values at its points, which is invariant
under the group. -/
structure PieceWeight (G E O Q : Type) [Group G] [MulAction G E] where
  /-- The function. -/
  toFun : (Q → G) → (O → E) → ℝ
  conj (g : G) (φ : Q → G) (ψ : O → E) :
    toFun (fun q => g * φ q * g⁻¹) (fun o => g • ψ o) = toFun φ ψ

namespace GroupPieces

variable {C : Type} {W : GroupPoints C} {O Q : Type} (L : GroupPieces W O Q) {G E : Type}
  [Group G] [MulAction G E] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Pieces at two base points are related when a path carries the one to the other. -/
def spaceSetoid : Setoid (Σ x : X, L.Pt (FundamentalGroup X x)) where
  r a b := ∃ p : Path a.1 b.1, L.map (fundamentalGroupMulEquivOfPath p) a.2 = b.2
  iseqv :=
    { refl := fun a => ⟨Path.refl _, by rw [mulEquivOfPath_refl, L.map_refl]⟩
      symm := fun {a b} ⟨p, hp⟩ => ⟨p.symm, by
        rw [← hp, ← L.map_trans, ← mulEquivOfPath_trans]
        refine Eq.trans ?_ (L.map_refl a.2)
        rw [← mulEquivOfPath_refl]
        exact congrArg (fun i => L.map i a.2) (mulEquivOfPath_congr
          ⟨(Path.Homotopy.reflTransSymm p).symm⟩)⟩
      trans := fun {a b c} ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p.trans q, by
        rw [mulEquivOfPath_trans, L.map_trans, hp, hq]⟩ }

variable (X) in
/-- The pieces of a space. -/
def SpacePiece : Type :=
  Quotient (L.spaceSetoid X)

variable (u : PieceWeight G E O Q) {c : E → C}

/-- The value of a function at a piece, over a flat bundle with an equivariant map. -/
def value {ρ : PathTransport X G} (f : W.SpaceMap c ρ) : L.SpacePiece X → ℝ :=
  Quotient.lift (fun a => u.toFun (fun q => ρ.holonomyHom a.1 (L.val q a.2))
    fun o => f.toFun a.1 (L.op o a.2)) fun a b ⟨p, hp⟩ => by
      rw [← hp]
      simp only [L.val_map, L.op_map, holonomyHom_mulEquivOfPath, f.map_path]
      exact (u.conj _ _ _).symm

/-- **The sum over all pieces** of the values of a function. -/
def pieceSum {ρ : PathTransport X G} (f : W.SpaceMap c ρ) : ℝ :=
  ∑ᶠ a : L.SpacePiece X, L.value u f a

/-- Isomorphic bundles have the same sum. -/
theorem pieceSum_gauge (hc : ∀ (g : G) e, c (g • e) = c e) {ρ : PathTransport X G} (k : X → G)
    (f : W.SpaceMap c ρ) : L.pieceSum u (f.gauge hc k) = L.pieceSum u f := by
  refine finsum_congr fun a => ?_
  induction a using Quotient.inductionOn with
  | _ a =>
    refine Eq.trans ?_ (u.conj (k a.1)⁻¹ _ _)
    refine congrArg (fun φ => u.toFun φ _) (funext fun q => ?_)
    rw [PathTransport.holonomyHom_gauge, inv_inv]

/-- The image of a piece under a homeomorphism. -/
def spacePieceMap (e : X ≃ₜ Y) : L.SpacePiece X → L.SpacePiece Y :=
  Quotient.map (fun a => ⟨e a.1, L.map (homeomorphEquiv e a.1) a.2⟩) fun a b ⟨p, hp⟩ =>
    ⟨p.map e.continuous, by
      rw [← L.map_trans, ← path_trans_homeomorphEquiv, L.map_trans, hp]⟩

/-- The pieces of homeomorphic spaces correspond. -/
theorem bijective_spacePieceMap (e : X ≃ₜ Y) : Bijective (L.spacePieceMap e) := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn with
    | _ a => induction b using Quotient.inductionOn with
      | _ b =>
        obtain ⟨x, a⟩ := a
        obtain ⟨x', b⟩ := b
        obtain ⟨p, hp⟩ := Quotient.exact h
        obtain ⟨q, rfl⟩ : ∃ q : Path x x', q.map e.continuous = p :=
          ⟨(p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
            (e.symm_apply_apply x').symm, Path.ext (funext fun t => e.apply_symm_apply (p t))⟩
        refine Quotient.sound ⟨q, (L.equiv (homeomorphEquiv e x')).injective ?_⟩
        refine Eq.trans ?_ hp
        exact (L.map_trans _ _ _).symm.trans ((congrArg (fun i => L.map i a)
          (path_trans_homeomorphEquiv e q)).trans (L.map_trans _ _ _))
  · induction b using Quotient.inductionOn with
    | _ b =>
      obtain ⟨y, b⟩ := b
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨a, rfl⟩ := (L.equiv (homeomorphEquiv e x)).surjective b
      exact ⟨Quotient.mk _ ⟨x, a⟩, rfl⟩

/-- Homeomorphic spaces have the same sum. -/
theorem pieceSum_comap (e : X ≃ₜ Y) {ρ : PathTransport Y G} (f : W.SpaceMap c ρ) :
    L.pieceSum u (f.comap e) = L.pieceSum u f := by
  refine Eq.trans (finsum_congr fun a => ?_)
    (finsum_comp_equiv (Equiv.ofBijective _ (L.bijective_spacePieceMap e)))
  induction a using Quotient.inductionOn with
  | _ a =>
    have h : ∀ v, (ρ.comap (e : C(X, Y))).holonomyHom a.1 v =
        ρ.holonomyHom (e a.1) (homeomorphEquiv e a.1 v) := fun v => by
      induction v using Quotient.inductionOn with
      | _ γ => rfl
    change u.toFun _ _ = u.toFun _ _
    simp only [h, L.val_map, L.op_map]
    rfl

end GroupPieces

/-- **The natural labels of equivariant maps**: sums over the pieces of finitely many kinds. -/
def closedLabelling {C : Type} {W : GroupPoints C} {ι : Type*} [Fintype ι] {O Q : ι → Type}
    (L : ∀ i, GroupPieces W (O i) (Q i)) {G E : Type} [Group G] [MulAction G E]
    (u : ∀ i, PieceWeight G E (O i) (Q i)) (c : E → C) (hc : ∀ (g : G) e, c (g • e) = c e) (n : ℕ) :
    ClosedLabelling n G where
  Point _ ρ := W.SpaceMap c ρ
  label f := ∑ i, (L i).pieceSum (u i) f
  exists_gauge ρ k := ⟨GroupPoints.SpaceMap.gaugeEquiv hc ρ k, fun f =>
    Finset.sum_congr rfl fun i _ => (L i).pieceSum_gauge (u i) hc k f⟩
  exists_comap e ρ := ⟨Equiv.ofBijective _ (GroupPoints.SpaceMap.bijective_comap e ρ), fun f =>
    Finset.sum_congr rfl fun i _ => (L i).pieceSum_comap (u i) e f⟩

end UniversalPairing
