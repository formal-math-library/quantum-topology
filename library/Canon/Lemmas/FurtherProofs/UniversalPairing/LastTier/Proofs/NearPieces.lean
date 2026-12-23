/-
The pieces of two unions near their common second part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OwnPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.PartExchange

/-!
# Pieces near the common part of two unions

Exceptional fibres and framed tori are homomorphisms of a commutative group, and the classes of two
of their values are fibre classes.  Two unions have the same second part, and the pieces of the
first parts at the surface are the same, too.  Then the pieces of the one union that do not belong
to its first part alone correspond to those of the other one.

## Main definitions

* `UniversalPairing.GroupPieces.IsFibreKind`: pieces that are homomorphisms with two fibre classes.
* `UniversalPairing.GroupPieces.NearRel`: pieces that come from one homomorphism to the group of the
  common part.

## Main results

* `UniversalPairing.GroupPieces.IsFibreKind.isPartnership`: the correspondence.
* `UniversalPairing.isFibreKind_exceptionalFibres`, `UniversalPairing.isFibreKind_framedTori`: the
  two kinds.
-/

open Function MulAction
open Canon (Piece)

namespace UniversalPairing

variable {Q : Type} [CommGroup Q]

/-- A homomorphism into the range of an injective one factors through it. -/
theorem exists_comp_eq_of_range_le {H G : Type*} [Group H] [Group G] {f : H →* G}
    (hf : Injective f) {θ : Q →* G} (h : θ.range ≤ f.range) : ∃ η : Q →* H, f.comp η = θ :=
  ⟨(f.ofInjective hf).symm.toMonoidHom.comp (θ.codRestrict f.range fun k => h ⟨k, rfl⟩),
    MonoidHom.ext fun k => congrArg Subtype.val
      ((f.ofInjective hf).apply_symm_apply ⟨θ k, h ⟨k, rfl⟩⟩)⟩

namespace GroupPieces

/-- A homomorphism is that of a piece. -/
def Carries {C O : Type} {V : GroupPoints C} (L : GroupPieces V O Q) {Γ : Type} [Group Γ]
    (θ : Q →* Γ) : Prop :=
  ∃ z : L.Pt Γ, ∀ k, L.val k z = θ k

/-- **Pieces that are homomorphisms with two fibre classes**, those of the values at `p` and at `q`.
A homomorphism near the second part of a union is moved to such ones by the larger part alone. -/
structure IsFibreKind (L : GroupPieces marks Bool Q) (p q : Q) : Prop where
  exists_hom {Γ : Type} [Group Γ] (z : L.Pt Γ) : ∃ θ : Q →* Γ, ∀ k, L.val k z = θ k
  ext {Γ : Type} [Group Γ] {z z' : L.Pt Γ} : (∀ k, L.val k z = L.val k z') → z = z'
  isFibre {Γ : Type} [Group Γ] (z : L.Pt Γ) :
    (L.op false z).IsFibre (L.val p z) ∧ (L.op true z).IsFibre (L.val q z)
  exists_or {G V W : Type} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V} {a b : V}
    {F : SimpleGraph W} {v : W} (hG : IsPartTree G T a b F v) {θ : Q →* G} : L.Carries θ →
      (∃ x : V, θ.range ≤ stabilizer G x) ∨ (PowerClass.mk (θ p)).IsHorizontal V ∨
        (PowerClass.mk (θ q)).IsHorizontal V
  mem_stabilizer {G V W : Type} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V}
    {a b : V} {F : SimpleGraph W} {v : W} (hG : IsPartTree G T a b F v) {θ : Q →* G} :
      L.Carries θ → IsNear T b θ p q → ∀ {g : G}, IsNear T b (conjHom g θ) p q → g ∈ stabilizer G v

section Partnership

variable {L : GroupPieces marks Bool Q} {p q : Q} {X X' W W' H Λ E : Type} [TopologicalSpace X]
  [TopologicalSpace X'] {c : X} {c' : X'} [MulAction (FundamentalGroup X c) W]
  [MulAction (FundamentalGroup X' c') W'] [Group H] [Group Λ] [MulAction Λ E] {K₁ K₂ : Set X}
  {K₁' K₂' : Set X'}

variable (L p q) in
/-- **Pieces of two unions that come from one homomorphism** to the group of the common part, near
the second part. -/
def NearRel {V V' : Type} [MulAction (FundamentalGroup X c) V]
    [MulAction (FundamentalGroup X' c') V'] (T : SimpleGraph V) (b : V) (T' : SimpleGraph V')
    (b' : V') (f : H →* FundamentalGroup X c) (f' : H →* FundamentalGroup X' c')
    (z : L.SpacePiece X) (z' : L.SpacePiece X') : Prop :=
  ∃ (η : Q →* H) (y : L.Pt (FundamentalGroup X c)) (y' : L.Pt (FundamentalGroup X' c')),
    (L.spacePiece y = z ∧ L.spacePiece y' = z') ∧
      ((∀ k, L.val k y = f (η k)) ∧ ∀ k, L.val k y' = f' (η k)) ∧
        IsNear T b (f.comp η) p q ∧ IsNear T' b' (f'.comp η) p q

theorem flip_nearRel {V V' : Type} [MulAction (FundamentalGroup X c) V]
    [MulAction (FundamentalGroup X' c') V'] {T : SimpleGraph V} {b : V} {T' : SimpleGraph V'}
    {b' : V'} {f : H →* FundamentalGroup X c} {f' : H →* FundamentalGroup X' c'} :
    flip (L.NearRel p q T b T' b' f f') = L.NearRel p q T' b' T b f' f := by
  funext z' z
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨η, y, y', h1, h2, h3⟩ <;>
    exact ⟨η, y', y, h1.symm, h2.symm, h3.symm⟩

/-- **The pieces that do not belong to the first part alone** correspond. -/
theorem IsFibreKind.isPartnership (hL : L.IsFibreKind p q) [PathConnectedSpace X]
    {T : SimpleGraph (Piece c K₁ ⊕ Piece c K₂)} {a : Piece c K₁} {b : Piece c K₂}
    {F : SimpleGraph W} {v : W} (hG : IsPartTree (FundamentalGroup X c) T (.inl a) (.inr b) F v)
    {T' : SimpleGraph (Piece c' K₁' ⊕ Piece c' K₂')} {a' : Piece c' K₁'} {b' : Piece c' K₂'}
    {F' : SimpleGraph W'} {v' : W'}
    (hG' : IsPartTree (FundamentalGroup X' c') T' (.inl a') (.inr b') F' v') {k : Λ →* H}
    {f : H →* FundamentalGroup X c} {f' : H →* FundamentalGroup X' c'}
    {ε : E → Piece c K₁ ⊕ Piece c K₂} {ε' : E → Piece c' K₁' ⊕ Piece c' K₂'}
    (hH : IsCommonPart T (.inr b) v T' (.inr b') v' k f f' ε ε')
    (hK : ∀ {η : Q →* H}, L.Carries (f.comp η) → IsNear T (.inr b) (f.comp η) p q →
      L.Carries (f'.comp η)) (S : Set (L.SpacePiece X')) :
    IsPartnership {z | L.IsOwn K₁ K₂ c z} S (L.NearRel p q T (.inr b) T' (.inr b') f f') where
  eq := by
    rintro _ _ _ ⟨η, y, y', ⟨rfl, rfl⟩, ⟨h1, h1'⟩, h2, h2'⟩ ⟨ζ, z, z', ⟨e, rfl⟩, ⟨h3, h3'⟩, h4, h4'⟩
    obtain ⟨g, rfl⟩ := L.spacePiece_eq_iff.1 e.symm
    have hg : f.comp ζ = conjHom g (f.comp η) := MonoidHom.ext fun k =>
      (h3 k).symm.trans ((L.val_map k _ y).trans (congrArg (fun x => g * x * g⁻¹) (h1 k)))
    obtain ⟨x, rfl⟩ := hH.range_eq.ge (hL.mem_stabilizer hG ⟨y, h1⟩ h2 (hg ▸ h4))
    refine L.spacePiece_eq_iff.2 ⟨f' x, hL.ext fun k => ?_⟩
    have h5 : ζ k = x * η k * x⁻¹ := hH.injective (by
      rw [map_mul, map_mul, map_inv]
      exact DFunLike.congr_fun hg k)
    rw [h3', h5, L.val_map, h1', map_mul, map_mul, map_inv]
    rfl
  mem := by
    rintro _ _ ⟨η, y, y', ⟨rfl, rfl⟩, ⟨h1, -⟩, h2, -⟩ ⟨z, e, u, hu⟩
    obtain ⟨g, rfl⟩ := L.spacePiece_eq_iff.1 e
    have key : ∀ x : Piece c K₁ ⊕ Piece c K₂,
        (f.comp η).range ≤ stabilizer _ x ↔ x = g • Sum.inl u := fun x => by
      rw [← inv_smul_eq_iff, ← hu]
      constructor
      · intro h k
        have h3 := h ⟨k, (h1 k).symm⟩
        rwa [L.val_map, MulAut.conj_apply, mem_stabilizer_iff, mul_smul, mul_smul,
          ← eq_inv_smul_iff] at h3
      · rintro h _ ⟨k, rfl⟩
        change f (η k) • x = x
        rw [← h1, L.val_map, MulAut.conj_apply, mul_smul, mul_smul, ← eq_inv_smul_iff]
        exact h k
    have h3 := (key _).2 rfl
    rcases h2.le_or with h | h | h
    · exact absurd ((key _).1 h) Sum.inr_ne_inl
    · exact (h _ ⟨_, h3 ⟨p, rfl⟩, rfl⟩).elim
    · exact (h _ ⟨_, h3 ⟨q, rfl⟩, rfl⟩).elim
  exists_partner := by
    intro z hz
    obtain ⟨y, rfl⟩ := L.spacePiece_surjective c z
    obtain ⟨θ, hθ⟩ := hL.exists_hom y
    obtain ⟨g, h⟩ := hG.fixesOnly_or_isNear (hL.exists_or hG ⟨y, hθ⟩)
    have hy : ∀ k, L.val k (L.map (MulAut.conj g) y) = conjHom g θ k := fun k =>
      (L.val_map k _ y).trans (congrArg (fun x => g * x * g⁻¹) (hθ k))
    have e : L.spacePiece (L.map (MulAut.conj g) y) = L.spacePiece y :=
      (L.spacePiece_eq_iff.2 ⟨g, rfl⟩).symm
    rcases h with h | h
    · refine (hz ⟨_, e, a, fun u => Iff.trans ?_ (h u)⟩).elim
      simp only [hy]
      exact ⟨by rintro h _ ⟨k, rfl⟩; exact h k, fun h k => h ⟨k, rfl⟩⟩
    · obtain ⟨⟨hp, -⟩, hq, -⟩ := hL.isFibre (L.map (MulAut.conj g) y)
      rw [hy] at hp hq
      obtain ⟨η, hη⟩ := exists_comp_eq_of_range_le hH.injective
        ((hG.range_le h hp hq).trans hH.range_eq.ge)
      rw [← hη] at hy h hp hq
      obtain ⟨y', hy'⟩ := hK ⟨_, hy⟩ h
      exact ⟨_, η, _, y', ⟨e, rfl⟩, ⟨hy, hy'⟩, h, hH.isNear hG hG' hp hq h⟩

/-- **Partners have equal values** for flat bundles that agree on the common part, and equivariant
maps that agree on its marks. -/
theorem IsFibreKind.value_eq (hL : L.IsFibreKind p q) {V V' : Type}
    [MulAction (FundamentalGroup X c) V] [MulAction (FundamentalGroup X' c') V'] {T : SimpleGraph V}
    {b : V} {T' : SimpleGraph V'} {b' : V'} {f : H →* FundamentalGroup X c}
    {f' : H →* FundamentalGroup X' c'} {G D : Type} [Group G] [MulAction G D]
    (u : PieceWeight G D Bool Q) {d : D → Fin 3} {ρ : PathTransport X G} {ρ' : PathTransport X' G}
    {m : marks.SpaceMap d ρ} {m' : marks.SpaceMap d ρ'}
    (hρ : ∀ x, ρ.holonomyHom c (f x) = ρ'.holonomyHom c' (f' x))
    (hm : ∀ x, (PowerClass.mk (f x)).LivesAt T b → ∀ {w w'}, Mark.IsFibre (f x) w →
      Mark.IsFibre (f' x) w' → m.toFun c w = m'.toFun c' w') {z : L.SpacePiece X}
    {z' : L.SpacePiece X'} (h : L.NearRel p q T b T' b' f f' z z') :
    L.value u m z = L.value u m' z' := by
  obtain ⟨η, y, y', ⟨rfl, rfl⟩, ⟨h1, h1'⟩, h2, -⟩ := h
  have h3 := hL.isFibre y
  have h3' := hL.isFibre y'
  rw [h1, h1] at h3
  rw [h1', h1'] at h3'
  change u.toFun _ _ = u.toFun _ _
  congr 1
  · funext k
    rw [h1, h1', hρ]
  · funext o
    cases o
    exacts [hm _ h2.left h3.1 h3'.1, hm _ h2.right h3.2 h3'.2]

end Partnership

/-- Homomorphisms with a property and with two fibre classes. -/
theorem isFibreKind_ofHom {K : ∀ {Γ : Type} [Group Γ], (Q →* Γ) → Prop} {p q : Q}
    {L : GroupPieces marks Bool Q}
    (hL : ∃ hP, L = .ofHom id (fun θ v w => K θ ∧ v.IsFibre (θ p) ∧ w.IsFibre (θ q)) hP)
    (hor : ∀ {G V W : Type} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V} {a b : V}
      {F : SimpleGraph W} {v : W}, IsPartTree G T a b F v → ∀ {θ : Q →* G}, K θ →
        (∃ x : V, θ.range ≤ stabilizer G x) ∨ (PowerClass.mk (θ p)).IsHorizontal V ∨
          (PowerClass.mk (θ q)).IsHorizontal V)
    (hmem : ∀ {G V W : Type} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V}
      {a b : V} {F : SimpleGraph W} {v : W}, IsPartTree G T a b F v → ∀ {θ : Q →* G}, K θ →
        IsNear T b θ p q → ∀ {g : G}, IsNear T b (conjHom g θ) p q → g ∈ stabilizer G v) :
    L.IsFibreKind p q := by
  obtain ⟨hP, rfl⟩ := hL
  exact {
    exists_hom := fun z => ⟨z.1.1, fun _ => rfl⟩
    ext := fun {Γ _ z z'} h => by
      obtain ⟨⟨θ, v⟩, h1, ⟨_, h2⟩, _, h3⟩ := z
      obtain ⟨⟨θ', v'⟩, h1', ⟨_, h2'⟩, _, h3'⟩ := z'
      obtain rfl : θ = θ' := MonoidHom.ext h
      refine Subtype.ext (Prod.ext rfl (funext fun o => ?_))
      cases o
      exacts [h2.trans h2'.symm, h3.trans h3'.symm]
    isFibre := fun z => z.2.2
    exists_or := fun hG θ ⟨z, hz⟩ => by
      obtain rfl : z.1.1 = θ := MonoidHom.ext hz
      exact hor hG z.2.1
    mem_stabilizer := fun hG θ ⟨z, hz⟩ => by
      obtain rfl : z.1.1 = θ := MonoidHom.ext hz
      exact hmem hG z.2.1 }

end GroupPieces

section Kinds

variable {G G' V V' W W' H Λ E : Type} [Group G] [Group G'] [MulAction G V] [MulAction G' V']
  [MulAction G W] [MulAction G' W'] {T : SimpleGraph V} {T' : SimpleGraph V'} {F : SimpleGraph W}
  {F' : SimpleGraph W'} {a b : V} {a' b' : V'} {v : W} {v' : W'} [Group H] [Group Λ]
  [MulAction Λ E] {k : Λ →* H} {f : H →* G} {f' : H →* G'} {ε : E → V} {ε' : E → V'}
  (hG : IsPartTree G T a b F v) (hG' : IsPartTree G' T' a' b' F' v')
  (hH : IsCommonPart T b v T' b' v' k f f' ε ε')

/-- **Exceptional fibres.** -/
theorem isFibreKind_exceptionalFibres :
    exceptionalFibres.IsFibreKind (.ofAdd 1) (.ofAdd 1) :=
  GroupPieces.isFibreKind_ofHom (K := fun θ => IsExceptionalMarking {c | IsFibreClass c} θ) ⟨_, rfl⟩
    (fun hG θ _ => hG.exists_or_of_exceptional θ) fun {G V W _ _ _ T a b F v} hG θ hθ h g hg => by
      have hc : IsFibreClass (PowerClass.mk (θ (.ofAdd 1))) := hθ.mem
      have hc' : IsFibreClass (PowerClass.mk (conjHom g θ (.ofAdd 1))) := hc.smul g
      have h1 : θ (.ofAdd 1) • v = v := hG.range_le h hc hc ⟨_, rfl⟩
      have h2 : θ (.ofAdd 1) • g⁻¹ • v = g⁻¹ • v := by
        have h3 : conjHom g θ (.ofAdd 1) • v = v := hG.range_le hg hc' hc' ⟨_, rfl⟩
        rwa [conjHom_apply, mul_smul, mul_smul, ← eq_inv_smul_iff] at h3
      rw [mem_stabilizer_iff, ← eq_inv_smul_iff]
      exact eq_of_smul_eq hG.commutative hG.not_isCyclic (fun k _ hk => mem_zpowers_of_mem_range
        (hθ.centralizer_eq.le (Subgroup.mem_centralizer_singleton_iff.2 hk.eq))) h1 h2

include hG hG' hH in
/-- Exceptional fibres near the common part of two unions are so in both. -/
theorem exceptionalFibres_carries {η : Multiplicative ℤ →* H}
    (h : exceptionalFibres.Carries (f.comp η)) (hn : IsNear T b (f.comp η) (.ofAdd 1) (.ofAdd 1)) :
    exceptionalFibres.Carries (f'.comp η) := by
  obtain ⟨z, hz⟩ := h
  have e : z.1.1 = f.comp η := MonoidHom.ext hz
  have h' := hH.isExceptionalMarking hG hG' (e ▸ z.2.1) hn.left
  exact ⟨⟨(f'.comp η, fun _ => .fibre _ h'.mem), h', ⟨_, rfl⟩, ⟨_, rfl⟩⟩, fun _ => rfl⟩

/-- **Framed tori.** -/
theorem isFibreKind_framedTori (m n : ℤ) :
    (framedTori m n).IsFibreKind (.ofAdd (1, 0)) (.ofAdd (m, n)) :=
  GroupPieces.isFibreKind_ofHom (K := fun τ => IsTorusMarking {c | IsFibreClass c} τ m n) ⟨_, rfl⟩
    (fun hG _ hτ => hG.exists_or_of_torus hτ) fun hG _ hτ h _ hg =>
      hG.mem_stabilizer_of_isNear h hτ.left hτ.right hτ.ne hg.left hg.right

include hG hG' hH in
/-- Framed tori near the common part of two unions are so in both. -/
theorem framedTori_carries {m n : ℤ} {η : Multiplicative (ℤ × ℤ) →* H}
    (h : (framedTori m n).Carries (f.comp η))
    (hn : IsNear T b (f.comp η) (.ofAdd (1, 0)) (.ofAdd (m, n))) :
    (framedTori m n).Carries (f'.comp η) := by
  obtain ⟨z, hz⟩ := h
  have e : z.1.1 = f.comp η := MonoidHom.ext hz
  have h' := hH.isTorusMarking hG hG' (e ▸ z.2.1) hn
  exact ⟨⟨(f'.comp η, fun o => bif o then .fibre _ h'.right else .fibre _ h'.left), h', ⟨_, rfl⟩,
    ⟨_, rfl⟩⟩, fun _ => rfl⟩

end Kinds

end UniversalPairing
