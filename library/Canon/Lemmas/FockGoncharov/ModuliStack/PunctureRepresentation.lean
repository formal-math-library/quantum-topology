/-
Framed representations of the fundamental group of a punctured surface over any field.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Representation

/-!
# The variety of framed representations

Fock and Goncharov define the moduli stack of framed `PGL_m`-local systems on a punctured surface as
the quotient by `PGL_m` of the variety of framed representations.  Its points over a field `K` are
the homomorphisms from the fundamental group to `PGL_m(K)` with a flag for each puncture that is
fixed by the loops round it.

## Main definitions and statements

* `FockGoncharov.PunctureRepresentation K D m`: the points of the variety over `K`.
* `FockGoncharov.PunctureRepresentation.IsOf`: the framed representation of a framed local system.
* `FockGoncharov.PunctureRepresentation.existsUnique_isOf`: each system has exactly one.
* `FockGoncharov.PunctureRepresentation.exists_isOf_eq`: every framed representation occurs.
* `FockGoncharov.PunctureRepresentation.isIsomorphic_iff`: systems are isomorphic exactly when their
  framed representations differ by an element of `PGL_m(K)`.
* `FockGoncharov.PunctureRepresentation.equivFramedRep`: over the complex numbers they are those of
  `ComparisonTheorems.FramedModuli`.
-/

open CategoryTheory Filter Topology
open scoped MatrixGroups

noncomputable section

universe u v

namespace FockGoncharov

open ComparisonTheorems.FramedModuli

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {x₀ : ↥((P : Set M)ᶜ)}

/-- A **framed representation** over `K` (Fock and Goncharov, Definition 2.2): a homomorphism from
the fundamental group at `x₀` to `PGL_m(K)` and for each puncture a flag fixed by the loops that run
to its disc, in it, and back.  These are the points over `K` of a variety. -/
@[ext]
structure PunctureRepresentation (K : Type v) [Field K] (D : Discs P x₀) (m : ℕ) where
  /-- The homomorphism. -/
  hom : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K)
  /-- The flags. -/
  flag : P → Flag K m
  fixed (p : P) (δ : Path (D.base p) (D.base p)) : (∀ t, (δ t : M) ∈ D.disc p) →
    hom (FundamentalGroup.fromPath ⟦((D.arc p).trans δ).trans (D.arc p).symm⟧) • flag p = flag p

namespace PunctureRepresentation

variable {D : Discs P x₀}

/-- `r` is the framed representation **of** the framed local system `L`: its homomorphism is the
monodromy, and its flags, carried to points near the punctures, are the framing. -/
def IsOf (r : PunctureRepresentation K D m) (L : FramedLocalSystem K m P) : Prop :=
  L.monodromy x₀ = r.hom ∧
    ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ γ : Path (D.base p) z,
      (∀ t, (γ t : M) ∈ D.disc p) →
        L.flag p z = transport L.localSystem ((D.arc p).trans γ) • r.flag p

/-- Near a puncture there are points of its disc, and paths to them in the disc. -/
theorem exists_path {p : P} {s : Set ↥((P : Set M)ᶜ)}
    (hs : s ∈ comap (Subtype.val : ↥((P : Set M)ᶜ) → M) (𝓝 (p : M))) :
    ∃ z ∈ s, ∃ γ : Path (D.base p) z, ∀ t, (γ t : M) ∈ D.disc p := by
  have := D.neBot p
  obtain ⟨z, hz, hzD⟩ := this.nonempty_of_mem (inter_mem hs (preimage_mem_comap (D.disc_mem p)))
  exact ⟨z, hz, D.joined p z hzD⟩

/-- Where the framing is flat, its flags near the puncture come from one flag at the base point. -/
theorem exists_flag_eq (D : Discs P x₀) (p : P) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ W ∈ 𝓝 (p : M), ∀ L : FramedLocalSystem K m P,
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        L.flag p y = transport L.localSystem γ • L.flag p x) →
      ∃ F : Flag K m, ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ W → ∀ γ : Path (D.base p) z,
        (∀ t, (γ t : M) ∈ D.disc p) →
          L.flag p z = transport L.localSystem ((D.arc p).trans γ) • F := by
  obtain ⟨W, hW, hshrink⟩ := D.shrink p U hU
  obtain ⟨w, hw, δ, hδ⟩ := exists_path (D := D) (preimage_mem_comap hW)
  refine ⟨W, hW, fun L hflat => ⟨(transport L.localSystem ((D.arc p).trans δ))⁻¹ • L.flag p w,
    fun z hz γ hγ => ?_⟩⟩
  obtain ⟨ε, hε, hh⟩ := hshrink w z (δ.symm.trans γ) hw hz (trans_mem (fun t => hδ _) hγ)
  rw [hflat w z ε hε, ← transport_eq_of_homotopic _ hh, smul_smul, transport_trans, transport_trans,
    transport_trans, transport_symm]
  congr 1
  group

/-- Every framed local system has a framed representation. -/
theorem exists_isOf (D : Discs P x₀) (L : FramedLocalSystem K m P) :
    ∃ r : PunctureRepresentation K D m, r.IsOf L := by
  have h : ∀ p : P, ∃ F : Flag K m, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)),
      ∀ γ : Path (D.base p) z, (∀ t, (γ t : M) ∈ D.disc p) →
        L.flag p z = transport L.localSystem ((D.arc p).trans γ) • F := fun p => by
    obtain ⟨U, hU, hflat⟩ := L.flag_flat p
    obtain ⟨W, hW, h⟩ := exists_flag_eq (K := K) (m := m) D p hU
    obtain ⟨F, hF⟩ := h L hflat
    exact ⟨F, mem_of_superset (preimage_mem_comap hW) fun z hz => hF z hz⟩
  choose F hF using h
  refine ⟨⟨L.monodromy x₀, F, fun p δ hδ => ?_⟩, rfl, hF⟩
  obtain ⟨z, hz, γ, hγ⟩ := exists_path (D := D) (hF p)
  have h1 := hz γ hγ
  have h2 := hz (δ.trans γ) (trans_mem hδ hγ)
  rw [h1] at h2
  simp only [transport_trans, mul_smul, smul_left_cancel_iff] at h2
  show transport L.localSystem (((D.arc p).trans δ).trans (D.arc p).symm) • F p = F p
  simp only [transport_trans, transport_symm, mul_smul]
  rw [← h2, inv_smul_smul]

/-- A framed local system has one framed representation only. -/
theorem IsOf.eq {L : FramedLocalSystem K m P} {r r' : PunctureRepresentation K D m} (h : r.IsOf L)
    (h' : r'.IsOf L) : r = r' := by
  refine PunctureRepresentation.ext (h.1.symm.trans h'.1) (funext fun p => ?_)
  obtain ⟨z, ⟨hz, hz'⟩, γ, hγ⟩ := exists_path (D := D) ((h.2 p).and (h'.2 p))
  exact smul_left_cancel _ ((hz γ hγ).symm.trans (hz' γ hγ))

/-- **Every framed local system has exactly one framed representation.** -/
theorem existsUnique_isOf (D : Discs P x₀) (L : FramedLocalSystem K m P) :
    ∃! r : PunctureRepresentation K D m, r.IsOf L :=
  let ⟨r, hr⟩ := exists_isOf D L
  ⟨r, hr, fun _ h => h.eq hr⟩

/-- Where the framing is flat, its flags near the puncture are those of the framed
representation. -/
theorem exists_nhds_flag_eq (D : Discs P x₀) (p : P) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ W ∈ 𝓝 (p : M), ∀ (L : FramedLocalSystem K m P) (r : PunctureRepresentation K D m), r.IsOf L →
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        L.flag p y = transport L.localSystem γ • L.flag p x) →
      ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ W → ∀ γ : Path (D.base p) z,
        (∀ t, (γ t : M) ∈ D.disc p) →
          L.flag p z = transport L.localSystem ((D.arc p).trans γ) • r.flag p := by
  obtain ⟨W, hW, h⟩ := exists_flag_eq (K := K) (m := m) D p hU
  refine ⟨W, hW, fun L r hr hflat z hz γ hγ => ?_⟩
  obtain ⟨F, hF⟩ := h L hflat
  obtain ⟨w, ⟨hw, hwW⟩, δ, hδ⟩ := exists_path (D := D) ((hr.2 p).and (preimage_mem_comap hW))
  rw [hF z hz γ hγ, smul_left_cancel _ ((hF w hwW δ hδ).symm.trans (hw δ hδ))]

/-! ### Isomorphism classes -/

/-- The action of `PGL_m(K)` on framed representations. -/
instance : MulAction PGL(m, K) (PunctureRepresentation K D m) where
  smul a r :=
    { hom := (MulAut.conj a).toMonoidHom.comp r.hom
      flag := fun p => a • r.flag p
      fixed := fun p δ hδ => by
        show (a * r.hom _ * a⁻¹) • a • r.flag p = _
        rw [smul_smul, inv_mul_cancel_right, mul_smul, r.fixed p δ hδ] }
  one_smul r := PunctureRepresentation.ext (MonoidHom.ext fun γ => by
    show 1 * r.hom γ * 1⁻¹ = _
    simp) (funext fun p => one_smul _ _)
  mul_smul a b r := PunctureRepresentation.ext (MonoidHom.ext fun γ => by
    show a * b * r.hom γ * (a * b)⁻¹ = a * (b * r.hom γ * b⁻¹) * a⁻¹
    group) (funext fun p => mul_smul _ _ _)

/-- An element of `PGL_m(K)` conjugates the values of a framed representation. -/
theorem smul_hom (a : PGL(m, K)) (r : PunctureRepresentation K D m)
    (γ : FundamentalGroup ↥((P : Set M)ᶜ) x₀) : (a • r).hom γ = a * r.hom γ * a⁻¹ :=
  rfl

/-- An element of `PGL_m(K)` moves the flags of a framed representation. -/
theorem smul_flag (a : PGL(m, K)) (r : PunctureRepresentation K D m) (p : P) :
    (a • r).flag p = a • r.flag p :=
  rfl

/-- An isomorphism moves the framed representation by its value at the base point. -/
theorem IsOf.smul {L L' : FramedLocalSystem K m P} {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    {r : PunctureRepresentation K D m} (h : r.IsOf L) (hη : L.IsIsomorphism L' η) :
    (η x₀ • r).IsOf L' := by
  refine ⟨MonoidHom.ext fun γ => ?_, fun p => ?_⟩
  · rw [smul_hom, ← h.1]
    exact Quotient.inductionOn γ fun γ => hη.1 x₀ x₀ γ
  · filter_upwards [h.2 p, hη.2 p] with z hz hz' γ hγ
    rw [hz', hz γ hγ, hη.1, smul_flag, smul_smul, smul_smul, inv_mul_cancel_right]

variable [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- The transport of a system along a path, by its monodromy and the transports to its ends. -/
theorem transport_eq (L : FramedLocalSystem K m P) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport L.localSystem γ = transport L.localSystem (way x₀ y) *
      L.monodromy x₀ (FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧) *
        (transport L.localSystem (way x₀ x))⁻¹ := by
  show _ = _ * transport L.localSystem (((way x₀ x).trans γ).trans (way x₀ y).symm) * _
  simp only [transport_trans, transport_symm]
  group

/-- The change of trivialisation with value `a` at the base point that carries the transport of `L`
to that of `L'`. -/
theorem exists_isIsomorphism {L L' : FramedLocalSystem K m P} {r : PunctureRepresentation K D m}
    {a : PGL(m, K)} (h : r.IsOf L) (h' : (a • r).IsOf L') :
    ∃ η, L.IsIsomorphism L' η ∧ η x₀ = a := by
  have htr : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), transport L'.localSystem γ =
      transport L'.localSystem (way x₀ y) * a * (transport L.localSystem (way x₀ y))⁻¹ *
        transport L.localSystem γ *
          (transport L'.localSystem (way x₀ x) * a * (transport L.localSystem (way x₀ x))⁻¹)⁻¹ :=
    fun x y γ => by
      rw [transport_eq (x₀ := x₀) L' γ, transport_eq (x₀ := x₀) L γ, h'.1, smul_hom, h.1]
      group
  have e : transport L'.localSystem (way x₀ x₀) * a * (transport L.localSystem (way x₀ x₀))⁻¹ =
      a := by
    have e' := DFunLike.congr_fun h'.1 (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)
    rw [smul_hom, ← h.1] at e'
    rw [show transport L'.localSystem (way x₀ x₀) =
      a * transport L.localSystem (way x₀ x₀) * a⁻¹ from e']
    group
  refine ⟨fun x => transport L'.localSystem (way x₀ x) * a *
    (transport L.localSystem (way x₀ x))⁻¹, ⟨htr, fun p => ?_⟩, e⟩
  filter_upwards [h.2 p, h'.2 p, preimage_mem_comap (D.disc_mem p)] with z hz hz' hzD
  obtain ⟨γ, hγ⟩ := D.joined p z hzD
  rw [hz' γ hγ, hz γ hγ, smul_flag, htr, e, smul_smul, smul_smul, inv_mul_cancel_right]

/-- **Framed local systems are isomorphic exactly when their framed representations lie in one orbit
of `PGL_m(K)`.** -/
theorem isIsomorphic_iff {L L' : FramedLocalSystem K m P} {r r' : PunctureRepresentation K D m}
    (h : r.IsOf L) (h' : r'.IsOf L') : L.IsIsomorphic L' ↔ ∃ a : PGL(m, K), a • r = r' := by
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η x₀, (h.smul hη).eq h'⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨η, hη, -⟩ := exists_isIsomorphism h h'
    exact ⟨η, hη⟩

/-- An automorphism of a framed local system that is trivial at one point is trivial. -/
theorem eq_one_of_apply_eq_one {L : FramedLocalSystem K m P} {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    (hη : L.IsIsomorphism L η) (h : η x₀ = 1) : η = 1 := by
  funext x
  have e := hη.1 x₀ x (way x₀ x)
  rw [h, inv_one, mul_one] at e
  exact mul_eq_right.1 e.symm

/-! ### Systems with a given framed representation -/

/-- The loop that runs to `x`, along `f` to `y` and back. -/
def loopOf (x₀ : ↥((P : Set M)ᶜ)) {x y : FundamentalGroupoid ↥((P : Set M)ᶜ)} (f : x ⟶ y) :
    FundamentalGroup ↥((P : Set M)ᶜ) x₀ :=
  FundamentalGroupoid.fromPath ⟦way x₀ x.as⟧ ≫ f ≫ FundamentalGroupoid.fromPath ⟦(way x₀ y.as).symm⟧

/-- The loop of a constant path is trivial. -/
theorem loopOf_id (x : FundamentalGroupoid ↥((P : Set M)ᶜ)) : loopOf x₀ (𝟙 x) = 1 := by
  show FundamentalGroupoid.fromPath ⟦way x₀ x.as⟧ ≫ 𝟙 x ≫ _ = 𝟙 _
  rw [Category.id_comp]
  exact congrArg FundamentalGroupoid.fromPath
    (Quotient.sound ⟨(Path.Homotopy.reflTransSymm (way x₀ x.as)).symm⟩)

/-- The loop of a composite path is the product of the loops. -/
theorem loopOf_comp {x y z : FundamentalGroupoid ↥((P : Set M)ᶜ)} (f : x ⟶ y) (g : y ⟶ z) :
    loopOf x₀ (f ≫ g) = loopOf x₀ g * loopOf x₀ f := by
  have e : FundamentalGroupoid.fromPath ⟦(way x₀ y.as).symm⟧ ≫
      FundamentalGroupoid.fromPath ⟦way x₀ y.as⟧ = 𝟙 y :=
    congrArg FundamentalGroupoid.fromPath
      (Quotient.sound ⟨(Path.Homotopy.reflSymmTrans (way x₀ y.as)).symm⟩)
  show _ = loopOf x₀ f ≫ loopOf x₀ g
  simp only [loopOf, Category.assoc]
  rw [reassoc_of% e]

/-- The local system with the homomorphism `h` as its monodromy, in the trivialisation `τ`. -/
def systemOf (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) :
    FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K) where
  obj _ := SingleObj.star _
  map {x y} f := τ y.as * h (loopOf x₀ f) * (τ x.as)⁻¹
  map_id x := by
    rw [loopOf_id, map_one, mul_one, mul_inv_cancel]
    rfl
  map_comp {x y z} f g := by
    rw [loopOf_comp, map_mul]
    show _ = τ z.as * h (loopOf x₀ g) * (τ y.as)⁻¹ * (τ y.as * h (loopOf x₀ f) * (τ x.as)⁻¹)
    group

/-- The transport of `systemOf h τ` along a path, by the value of `h` at the loop of this path. -/
theorem transport_systemOf (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport (systemOf h τ) γ = τ y *
      h (FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧) * (τ x)⁻¹ := by
  have e : loopOf x₀ (FundamentalGroupoid.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧ :=
    (Category.assoc _ _ _).symm
  rw [← e]
  rfl

/-- The element of `PGL_m(K)` by which the monodromy of `systemOf h τ` at the base point differs
from `h`. -/
def twist (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) : PGL(m, K) :=
  τ x₀ * (h (FundamentalGroup.fromPath ⟦way x₀ x₀⟧))⁻¹

/-- The transport of `systemOf h τ` along a loop at the base point is the value of `h` there,
conjugated by `twist h τ`. -/
theorem transport_systemOf_loop (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) (γ : Path x₀ x₀) :
    transport (systemOf h τ) γ =
      twist h τ * h (FundamentalGroup.fromPath ⟦γ⟧) * (twist h τ)⁻¹ := by
  have e : FundamentalGroup.fromPath ⟦((way x₀ x₀).trans γ).trans (way x₀ x₀).symm⟧ =
      (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)⁻¹ * FundamentalGroup.fromPath ⟦γ⟧ *
        FundamentalGroup.fromPath ⟦way x₀ x₀⟧ :=
    Category.assoc (FundamentalGroupoid.fromPath ⟦way x₀ x₀⟧) (FundamentalGroupoid.fromPath ⟦γ⟧)
      (FundamentalGroupoid.fromPath ⟦(way x₀ x₀).symm⟧)
  rw [transport_systemOf, e, map_mul, map_mul, map_inv, twist]
  group

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- Flags fixed by the loops in a disc are carried to its points in one way. -/
theorem transport_arc_smul {ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K)}
    {p : P} {G : Flag K m}
    (hG : ∀ (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G = G)
    {z : ↥((P : Set M)ᶜ)} {γ γ' : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p)
    (hγ' : ∀ t, (γ' t : M) ∈ D.disc p) :
    transport ρ ((D.arc p).trans γ) • G = transport ρ ((D.arc p).trans γ') • G := by
  have h := hG (γ.trans γ'.symm) (trans_mem hγ fun t => hγ' _)
  nth_rw 2 [← h]
  simp only [transport_trans, transport_symm, smul_smul]
  congr 1
  group

open Classical in
/-- The framed local system with a given transport and given flags, brought to the discs along the
arcs. -/
def framedOf (D : Discs P x₀) (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K))
    (G : P → Flag K m)
    (hG : ∀ (p : P) (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G p = G p) :
    FramedLocalSystem K m P where
  localSystem := ρ
  flag p z := if h : (z : M) ∈ D.disc p then
    transport ρ ((D.arc p).trans (D.joined p z h).choose) • G p else G p
  flag_flat p := by
    refine ⟨D.disc p, D.disc_mem p, fun x y γ hγ => ?_⟩
    have hx : (x : M) ∈ D.disc p := by simpa using hγ 0
    have hy : (y : M) ∈ D.disc p := by simpa using hγ 1
    rw [dif_pos hx, dif_pos hy, transport_arc_smul (hG p) (D.joined p y hy).choose_spec
      (trans_mem (D.joined p x hx).choose_spec hγ)]
    simp only [transport_trans, mul_smul]

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- The flag of `framedOf D ρ G hG` at a point of the disc about `p` is the flag of `p`, brought
there along the arc and any path in the disc. -/
theorem flag_framedOf {ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K)}
    {G : P → Flag K m}
    (hG : ∀ (p : P) (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G p = G p)
    {p : P} {z : ↥((P : Set M)ᶜ)} {γ : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p) :
    (framedOf D ρ G hG).flag p z = transport ρ ((D.arc p).trans γ) • G p := by
  have hz : (z : M) ∈ D.disc p := by simpa using hγ 1
  exact (dif_pos hz).trans (transport_arc_smul (hG p) (D.joined p z hz).choose_spec hγ)

/-- The framed local system of a framed representation, in the trivialisation `τ`. -/
def system (r : PunctureRepresentation K D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) :
    FramedLocalSystem K m P :=
  framedOf D (systemOf r.hom τ) (fun p => twist r.hom τ • r.flag p) fun p δ hδ => by
    rw [transport_systemOf_loop, smul_smul, inv_mul_cancel_right, mul_smul, r.fixed p δ hδ]

/-- Its flags on the discs. -/
theorem flag_system (r : PunctureRepresentation K D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) {p : P}
    {z : ↥((P : Set M)ᶜ)} {γ : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p) :
    (system r τ).flag p z =
      transport (system r τ).localSystem ((D.arc p).trans γ) • twist r.hom τ • r.flag p :=
  flag_framedOf _ hγ

/-- Its framed representation is the given one, moved by an element of `PGL_m(K)`. -/
theorem isOf_system (r : PunctureRepresentation K D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, K)) :
    (twist r.hom τ • r).IsOf (system r τ) :=
  ⟨MonoidHom.ext fun γ => Quotient.inductionOn γ fun γ => transport_systemOf_loop r.hom τ γ,
    fun _ => Eventually.of_forall fun _ _ hγ => flag_system r τ hγ⟩

/-- **Every framed representation is that of a framed local system.** -/
theorem exists_isOf_eq (r : PunctureRepresentation K D m) :
    ∃ L : FramedLocalSystem K m P, r.IsOf L := by
  refine ⟨system r fun _ => r.hom (FundamentalGroup.fromPath ⟦way x₀ x₀⟧), ?_⟩
  have h := isOf_system r fun _ => r.hom (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)
  rwa [twist, mul_inv_cancel, one_smul] at h

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- Over the complex numbers the framed representations are those of `ComparisonTheorems.FramedModuli`. -/
def equivFramedRep : PunctureRepresentation ℂ D m ≃ FramedRep D m where
  toFun r := ⟨r.hom, r.flag, r.fixed⟩
  invFun r := ⟨r.hom, r.flag, r.fixed⟩

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- The framed representation of a complex system is the same in both senses. -/
theorem isRepOf_equivFramedRep {L : FramedLocalSystem ℂ m P} {r : PunctureRepresentation ℂ D m} :
    IsRepOf L (equivFramedRep r) ↔ r.IsOf L :=
  Iff.rfl

end PunctureRepresentation

end FockGoncharov
