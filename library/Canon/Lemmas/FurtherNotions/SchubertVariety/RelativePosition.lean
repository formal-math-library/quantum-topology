import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap

/-!
# The Schubert variety is the set of points of relative position at most `l`

A point of the affine Grassmannian of `G` over a field `L` is a torsor `E` on the disc over `L`
with an isomorphism `β : E|_{D*} ≅ E⁰|_{D*}` to the trivial torsor on the punctured disc. By the
Cartan decomposition the relative position `Inv(β)` is a dominant cocharacter, and `Gr^{≤l}` is the
set of the points with `Inv(β) ≤ l`. The library's `MatrixRealisation.schubertVariety` is the
closure of the orbit of `t^l` in the lattice model. This file proves that the two agree, for a
connected reductive group over an algebraically closed field of characteristic zero, where the
library has the Cartan decomposition, a dominant `l` and a level `N` of `t^l`: at all points,
closed or not, of the lattice model, and so at the rational points, which are the classes in the
affine Grassmannian.

## Main definitions

* `FurtherNotions.SchubertVariety.cartanEquiv`: the dominant cocharacters as double cosets of loops.
* `FurtherNotions.SchubertVariety.relativePosition`: `Inv(β)` as a dominant cocharacter, by the
  double coset `AlgebraicGeometry.DiscTorsor.relativePosition`.

## Main results

* `FurtherNotions.SchubertVariety.schubertVariety_eq_setOf_relativePosition_le`: the Schubert variety
  is the set of the points of the pairs `(E, β)` over fields with `Inv(β) ≤ l`.
* `FurtherNotions.SchubertVariety.mem_schubertVariety_iff_relativePosition_le`: the criterion for one
  pair.
* `FurtherNotions.SchubertVariety.schubertVariety_inter_closedPoints_eq_setOf`: the rational points.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra
open LanglandsTheory (loopTranslation)
open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace FurtherNotions.SchubertVariety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

section Position

variable (L : Type u) [Field L] [Algebra k L]

variable (k H) in
/-- The trivial torsor `E⁰` on the disc over `L`: its trivialisations over the disc and over the
punctured disc are `G(O)` and `G(F)`. -/
abbrev trivialTorsor : DiscTorsor.{u} k H L where
  Triv := ArcGroup k H L
  GenTriv := LoopGroup k H L
  restrict := ArcGroup.toLoopGroup k H L
  restrict_smul g φ := map_mul _ g φ

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The unit of `G(O)`, a trivialisation of the trivial torsor over the disc, restricts to the unit
of `G(F)`. -/
theorem trivialTorsor_restrict_one :
    (trivialTorsor k H L).restrict (1 : ArcGroup k H L) = (1 : LoopGroup k H L) :=
  map_one (ArcGroup.toLoopGroup k H L)

variable {L} in
/-- The automorphism `c` of `E⁰|_{D*}`, on trivialisations. -/
def rightMul (c : LoopGroup k H L) :
    (trivialTorsor k H L).GenTriv →[LoopGroup k H L] (trivialTorsor k H L).GenTriv where
  toFun ψ := ψ * c
  map_smul' x ψ := mul_assoc x ψ c

variable {L} in
omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The automorphism `c` moves the restriction of the unit trivialisation by `c`. -/
theorem rightMul_restrict_one_sdiv (c : LoopGroup k H L) :
    rightMul c ((trivialTorsor k H L).restrict (1 : ArcGroup k H L)) /ₛ
      (trivialTorsor k H L).restrict (1 : ArcGroup k H L) = c := by
  change ArcGroup.toLoopGroup k H L 1 * c / ArcGroup.toLoopGroup k H L 1 = c
  rw [map_one, one_mul, div_one]

variable (k H) in
/-- The double cosets `G(O)\G(F)/G(O)`, for `O = L⟦t⟧` and `F = L((t))`. -/
abbrev LoopDoubleCoset : Type u :=
  DoubleCoset.Quotient ((ArcGroup.toLoopGroup k H L).range : Set (LoopGroup k H L))
    (ArcGroup.toLoopGroup k H L).range

include hG in
/-- **The Cartan decomposition**: the dominant cocharacters `l` correspond to the double cosets
of `t^l`. -/
theorem bijective_cartan : Function.Bijective fun l : {l : X →+ ℤ // P.IsDominant l} =>
    (DoubleCoset.mk _ _ (loopTranslation P l.1 L) : LoopDoubleCoset k H L) := by
  constructor
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ h
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := (DoubleCoset.eq _ _ _ _).1 h
    exact Subtype.ext (LanglandsTheory.eq_of_doubleCoset_extension P L hG hl hm e).symm
  · intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨l, hl, a, b, rfl⟩ := LanglandsTheory.exists_cartan_extension P L hG g
    exact ⟨⟨l, hl⟩, (DoubleCoset.eq _ _ _ _).2 ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩⟩

/-- The bijection of the dominant cocharacters with the double cosets `G(O)\G(F)/G(O)`. -/
def cartanEquiv : {l : X →+ ℤ // P.IsDominant l} ≃ LoopDoubleCoset k H L :=
  Equiv.ofBijective _ (bijective_cartan hG P L)

variable {L}

/-- The **relative position** `Inv(β)` of an isomorphism `β : E₁|_{D*} ≅ E₂|_{D*}` of torsors on
the punctured disc over a field, as a dominant cocharacter. -/
def relativePosition {E₁ E₂ : DiscTorsor.{v} k H L}
    (β : E₂.GenTriv →[LoopGroup k H L] E₁.GenTriv) : X →+ ℤ :=
  ((cartanEquiv hG P L).symm (DiscTorsor.relativePosition β)).1

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The double coset of `β` is that of `φ₂ β φ₁⁻¹`, for any trivialisations over the disc. -/
theorem discTorsor_relativePosition_eq_mk {E₁ E₂ : DiscTorsor.{v} k H L}
    (β : E₂.GenTriv →[LoopGroup k H L] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv) :
    DiscTorsor.relativePosition β =
      DoubleCoset.mk _ _ (β (E₂.restrict φ₂) /ₛ E₁.restrict φ₁) := by
  refine (DoubleCoset.eq _ _ _ _).2 ⟨_, ⟨φ₂ /ₛ Classical.arbitrary E₂.Triv, rfl⟩, _,
    ⟨Classical.arbitrary E₁.Triv /ₛ φ₁, rfl⟩, ?_⟩
  refine smul_right_cancel (E₁.restrict φ₁) ?_
  rw [mul_smul, mul_smul, ← E₁.restrict_smul, sdiv_smul, sdiv_smul, sdiv_smul, ← map_smul,
    ← E₂.restrict_smul, sdiv_smul]

/-- The position of `β` is `l` exactly when `φ₂ β φ₁⁻¹` is in `G(O) t^l G(O)`. -/
theorem relativePosition_eq_iff {E₁ E₂ : DiscTorsor.{v} k H L}
    (β : E₂.GenTriv →[LoopGroup k H L] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    {l : X →+ ℤ} (hl : P.IsDominant l) :
    relativePosition hG P β = l ↔ ∃ a b : ArcGroup k H L,
      β (E₂.restrict φ₂) /ₛ E₁.restrict φ₁ = ArcGroup.toLoopGroup k H L a *
        loopTranslation P l L * ArcGroup.toLoopGroup k H L b := by
  have h : ∀ q : LoopDoubleCoset k H L, ((cartanEquiv hG P L).symm q).1 = l ↔
      DoubleCoset.mk _ _ (loopTranslation P l L) = q := fun q => by
    constructor
    · intro h
      have h' : (⟨l, hl⟩ : {l : X →+ ℤ // P.IsDominant l}) = (cartanEquiv hG P L).symm q :=
        Subtype.ext h.symm
      exact (congrArg (cartanEquiv hG P L) h').trans ((cartanEquiv hG P L).apply_symm_apply q)
    · rintro rfl
      exact congrArg Subtype.val ((cartanEquiv hG P L).symm_apply_apply ⟨l, hl⟩)
  rw [relativePosition, h, discTorsor_relativePosition_eq_mk β φ₁ φ₂, DoubleCoset.eq]
  exact ⟨fun ⟨_, ⟨a, ha⟩, _, ⟨b, hb⟩, e⟩ => ⟨a, b, by rw [ha, hb, e]⟩,
    fun ⟨a, b, e⟩ => ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩⟩

end Position

section Variety

attribute [local instance] zariskiTopologyPoints

variable (ρ : MatrixRealisation k H) {N : ℕ} {L : Type u} [Field L] [Algebra k L]

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- An arc on the right does not change the point of a loop. -/
theorem loopPoint_mul_arc {g : LoopGroup k H L} (hg : ρ.IsBounded N g) (b : ArcGroup k H L) :
    ρ.loopPoint N (g * ArcGroup.toLoopGroup k H L b) = ρ.loopPoint N g := by
  refine congrArg Limits.Pi.lift (funext fun j => ?_)
  congr 1
  exact ρ.window_mul_arc N j ((ρ.isBounded_iff N).1 hg j).1 b

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The level of `t^l` is the same over `k` and over `L`. -/
theorem isBounded_loopTranslation_iff {l : X →+ ℤ} :
    ρ.IsBounded N (loopTranslation P l L) ↔ ρ.IsBounded N (P.loopPoint l) := by
  rw [loopTranslation_eq_map]
  refine forall₅_congr fun j a b n _ => and_congr ?_ ?_ <;>
    exact map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective

include hG in
/-- The point of a loop `a t^ν b` of level `N` is in the cell of `ν`, and `t^ν` has level `N`. -/
theorem loopPoint_mem_schubertCell {ν : X →+ ℤ} (hν : P.IsDominant ν) {g : LoopGroup k H L}
    (hg : ρ.IsBounded N g) {a b : ArcGroup k H L}
    (e : g = ArcGroup.toLoopGroup k H L a * loopTranslation P ν L *
      ArcGroup.toLoopGroup k H L b) :
    ρ.IsBounded N (P.loopPoint ν) ∧
      (ρ.loopPoint N g).left (IsLocalRing.closedPoint L) ∈ ρ.schubertCell P N ν := by
  have hb : ρ.IsBounded N (loopTranslation P ν L) := by
    have h := hg.arc_mul_mul_arc a⁻¹ b⁻¹
    rwa [e, map_inv, map_inv, show ∀ x y z : LoopGroup k H L, x⁻¹ * (x * y * z) * z⁻¹ = y from
      fun x y z => by group] at h
  have hab : ρ.IsBounded N (ArcGroup.toLoopGroup k H L a * loopTranslation P ν L) := by
    simpa using hb.arc_mul_mul_arc a 1
  refine ⟨(isBounded_loopTranslation_iff P ρ).1 hb, ?_⟩
  rw [e, loopPoint_mul_arc ρ hab b]
  exact (mem_schubertCell_iff ρ N hG P hν ((isBounded_loopTranslation_iff P ρ).1 hb)).2
    ⟨L, _, _, a, rfl⟩

variable {l : X →+ ℤ} (hl : P.IsDominant l) (hb : ρ.IsBounded N (P.loopPoint l))
include hl hb

/-- **`Gr^{≤l}` at field points.** For a torsor `E` on the disc over a field `L` with an
isomorphism `β : E|_{D*} ≅ E⁰|_{D*}` and a trivialisation `φ` of `E` for which the loop `β φ⁻¹` has
level `N`, the point of the ambient is on the Schubert variety exactly when `Inv(β) ≤ l`. -/
theorem mem_schubertVariety_iff_relativePosition_le {E₁ E₂ : DiscTorsor.{v} k H L}
    (β : E₂.GenTriv →[LoopGroup k H L] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (hg : ρ.IsBounded N (β (E₂.restrict φ₂) /ₛ E₁.restrict φ₁)) :
    (ρ.loopPoint N (β (E₂.restrict φ₂) /ₛ E₁.restrict φ₁)).left (IsLocalRing.closedPoint L) ∈
      ρ.schubertVariety P N l ↔ P.DominanceLE (relativePosition hG P β) l := by
  have hν : P.IsDominant (relativePosition hG P β) := Subtype.prop _
  obtain ⟨a, b, e⟩ := (relativePosition_eq_iff hG P β φ₁ φ₂ hν).1 rfl
  obtain ⟨-, hmem⟩ := loopPoint_mem_schubertCell hG P ρ hν hg e
  obtain ⟨s, hs, hV⟩ := ρ.exists_finset_schubertVariety_eq hG P hl
    ⟨_, P.loopPoint l, ⟨hb, 1, by simp⟩, rfl⟩
  rw [hV]
  constructor
  · intro h
    obtain ⟨ν', hν', h'⟩ := Set.mem_iUnion₂.1 h
    rw [hs] at hν'
    by_contra hne
    refine Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hν hν'.1 fun h => hne (h ▸ hν'.2))
      hmem h'
  · exact fun h => Set.mem_iUnion₂.2 ⟨_, (hs _).2 ⟨hν, h⟩, hmem⟩

include hG in
/-- For dominant `ν ≤ l` the loop `t^ν` has the level of `t^l`. -/
theorem isBounded_loopPoint_of_dominanceLE {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (h : P.DominanceLE ν l) : ρ.IsBounded N (P.loopPoint ν) := by
  have hmem : P.grassmannianPoint ν ∈ closure (P.arcOrbit l) := by
    rw [P.closure_arcOrbit_eq hG hl]
    exact Set.mem_biUnion (show ν ∈ {ν | P.IsDominant ν ∧ P.DominanceLE ν l} from ⟨hν, h⟩)
      ⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩
  obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P
    ⟨_, P.loopPoint l, ⟨hb, 1, by simp⟩, rfl⟩ hmem
  exact ρ.isBounded_of_class_eq hG P he hg

/-- A loop of position at most `l` has the level of `t^l`. -/
theorem isBounded_of_relativePosition_le {E₁ E₂ : DiscTorsor.{v} k H L}
    (β : E₂.GenTriv →[LoopGroup k H L] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (h : P.DominanceLE (relativePosition hG P β) l) :
    ρ.IsBounded N (β (E₂.restrict φ₂) /ₛ E₁.restrict φ₁) := by
  have hν : P.IsDominant (relativePosition hG P β) := Subtype.prop _
  obtain ⟨a, b, e⟩ := (relativePosition_eq_iff hG P β φ₁ φ₂ hν).1 rfl
  rw [e]
  exact ((isBounded_loopTranslation_iff P ρ).2
    (isBounded_loopPoint_of_dominanceLE hG P ρ hl hb hν h)).arc_mul_mul_arc a b

/-- **`Gr^{≤l} = {(E, β) ∈ Gr | Inv(β) ≤ l}`**: the points of the Schubert variety, closed or not,
are the points of the pairs `(E, β)` over fields `L` with `Inv(β) ≤ l`. -/
theorem schubertVariety_eq_setOf_relativePosition_le :
    ρ.schubertVariety P N l = {x | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L)
      (E : DiscTorsor.{u} k H L) (β : (trivialTorsor k H L).GenTriv →[LoopGroup k H L] E.GenTriv)
      (φ : E.Triv), P.DominanceLE (relativePosition hG P β) l ∧
        (ρ.loopPoint N (β 1 /ₛ E.restrict φ)).left (IsLocalRing.closedPoint L) = x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hV⟩ := ρ.exists_finset_schubertVariety_eq hG P hl
      ⟨_, P.loopPoint l, ⟨hb, 1, by simp⟩, rfl⟩
    rw [hV] at hx
    obtain ⟨ν, hν, hx⟩ := Set.mem_iUnion₂.1 hx
    rw [hs] at hν
    obtain ⟨L, _, _, a, rfl⟩ := (mem_schubertCell_iff ρ N hG P hν.1
      (isBounded_loopPoint_of_dominanceLE hG P ρ hl hb hν.1 hν.2)).1 hx
    let g := ArcGroup.toLoopGroup k H L a * loopTranslation P ν L
    have hβ := rightMul_restrict_one_sdiv g
    refine ⟨L, _, _, trivialTorsor k H L, rightMul g, (1 : ArcGroup k H L), ?_, ?_⟩
    · rw [(relativePosition_eq_iff hG P (rightMul g) (1 : ArcGroup k H L) (1 : ArcGroup k H L)
        hν.1).2 ⟨a, 1, by rw [hβ, map_one, mul_one]⟩]
      exact hν.2
    · rw [← trivialTorsor_restrict_one, hβ]
  · rintro ⟨L, _, _, E, β, φ, h, rfl⟩
    have hb' := isBounded_of_relativePosition_le hG P ρ hl hb β φ (1 : ArcGroup k H L) h
    have hmem := (mem_schubertVariety_iff_relativePosition_le hG P ρ hl hb β φ (1 : ArcGroup k H L)
      hb').2 h
    have h1 : (trivialTorsor k H L).restrict (1 : ArcGroup k H L) = 1 := map_one _
    rwa [h1] at hmem

/-- **The rational points of `Gr^{≤l}`**: the closed points of the Schubert variety are the points
of the pairs `(E, β)` over `k` with `Inv(β) ≤ l`. -/
theorem schubertVariety_inter_closedPoints_eq_setOf :
    ρ.schubertVariety P N l ∩ closedPoints (ρ.latticeAmbient N k).left =
      {x | ∃ (E : DiscTorsor.{u} k H k)
        (β : (trivialTorsor k H k).GenTriv →[LoopGroup k H k] E.GenTriv) (φ : E.Triv),
        P.DominanceLE (relativePosition hG P β) l ∧
          ρ.loopClosedPoint N (β 1 /ₛ E.restrict φ) = x} := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := (ρ.schubertVariety_inter_closedPoints hG P
      ⟨_, P.loopPoint l, ⟨hb, 1, by simp⟩, rfl⟩).subset ⟨hx, hc⟩
    have hβ := rightMul_restrict_one_sdiv g
    refine ⟨trivialTorsor k H k, rightMul g, (1 : ArcGroup k H k), ?_, ?_⟩
    · refine (mem_schubertVariety_iff_relativePosition_le hG P ρ hl hb (rightMul g)
        (1 : ArcGroup k H k) (1 : ArcGroup k H k) (hβ.symm ▸ hg)).1 ?_
      rw [hβ]
      exact hx
    · rw [← trivialTorsor_restrict_one, hβ]
  · rintro ⟨E, β, φ, h, rfl⟩
    have hb' := isBounded_of_relativePosition_le hG P ρ hl hb β φ (1 : ArcGroup k H k) h
    have hmem := (mem_schubertVariety_iff_relativePosition_le hG P ρ hl hb β φ (1 : ArcGroup k H k)
      hb').2 h
    rw [trivialTorsor_restrict_one] at hmem
    exact ⟨hmem, ρ.isClosed_loopClosedPoint _⟩

end Variety

end FurtherNotions.SchubertVariety
