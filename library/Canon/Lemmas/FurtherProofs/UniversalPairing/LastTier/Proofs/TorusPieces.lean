/-
The labelled pieces at the tori of a part of a union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.BareTori

/-!
# The pieces at tori

Let a part of a closed three-manifold contain a torus, and let the marks next to the torus be marks
of this part, but not of one component of its boundary.  If one of them is a solid piece and the
other one is at the torus, then the torus is a dart of the solid piece.  If both are fibre classes,
then the torus has a basis with its first vector in the first class.  In both cases this is a free
piece of the part which carries the group of the torus.

## Main results

* `UniversalPairing.IsToral.stabilizer_inf_eq`: the torus between two fibre classes.
* `UniversalPairing.UnionMarks.exists_dart`: the dart of a solid piece.
* `UniversalPairing.UnionMarks.exists_torus`: the torus between two fibre classes as a free piece.
-/

open Function Set BordismB MulAction FundamentalGroup FieldTheoryResults.UniversalPairing
open Canon.TreeSplitting (commute_of_fix_two)

noncomputable section

namespace UniversalPairing

/-- **A basis of a free abelian group of rank two** with its first vector in a given class. -/
theorem exists_framing {G : Type*} [Group G] {E : Subgroup G} (e : E ≃* Multiplicative (ℤ × ℤ))
    {h k : G} (hh : h ∈ E) (hk : k ∈ E) (h1 : h ≠ 1) :
    ∃ (τ : Multiplicative (ℤ × ℤ) →* G) (a b : ℤ), Injective τ ∧ τ.range = E ∧
      PowerClass.mk (τ (.ofAdd (1, 0))) = .mk h ∧ τ (.ofAdd (a, b)) = k := by
  obtain ⟨⟨p, q⟩, hpq⟩ : ∃ v : ℤ × ℤ, e ⟨h, hh⟩ = .ofAdd v := ⟨_, rfl⟩
  have hne : ¬ (p = 0 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h1 (congrArg Subtype.val (e.injective (hpq.trans (map_one e).symm)))
  obtain ⟨d, p, q, hd, hc, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_iff.2 (by tauto))
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2 hc
  let σ : ℤ × ℤ ≃+ ℤ × ℤ :=
    { toFun v := (v.1 * p - v.2 * y, v.1 * q + v.2 * x)
      invFun v := (x * v.1 + y * v.2, p * v.2 - q * v.1)
      left_inv v := by
        ext
        · linear_combination v.1 * hxy
        · linear_combination v.2 * hxy
      right_inv v := by
        ext
        · linear_combination v.1 * hxy
        · linear_combination v.2 * hxy
      map_add' v w := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring }
  let τ : Multiplicative (ℤ × ℤ) ≃* E := (AddEquiv.toMultiplicative σ).trans e.symm
  refine ⟨E.subtype.comp τ.toMonoidHom, (σ.symm (e ⟨k, hk⟩).toAdd).1,
    (σ.symm (e ⟨k, hk⟩).toAdd).2, E.subtype_injective.comp τ.injective, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 τ.surjective, ← MonoidHom.range_eq_map,
      E.range_subtype]
  · refine PowerClass.mk_eq_mk.2 ⟨d, 1, by exact_mod_cast hd.ne', one_ne_zero, ?_⟩
    rw [zpow_one, ← map_zpow, ← ofAdd_zsmul]
    refine congrArg Subtype.val ((e.symm_apply_eq (x := Multiplicative.ofAdd (σ _))).2
      (Eq.trans ?_ hpq.symm))
    refine congrArg Multiplicative.ofAdd (Prod.ext ?_ ?_) <;> simp [σ, mul_comm]
  · have h2 : τ (.ofAdd (σ.symm (e ⟨k, hk⟩).toAdd)) = ⟨k, hk⟩ :=
      e.symm_apply_eq.2 (congrArg Multiplicative.ofAdd (σ.apply_symm_apply _))
    exact congrArg Subtype.val h2

/-- **The flat between two fibre classes** consists of the elements that keep both. -/
theorem IsFibreTree.stabilizer_inf_eq {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hT : IsFibreTree G T) {c d : PowerClass G} (hc : IsFibreClass c) (hd : IsFibreClass d)
    (hcd : c ≠ d) {E : Subgroup G} (hE : IsFlat E) (hcE : c.Meets E) (hdE : d.Meets E) :
    stabilizer G c ⊓ stabilizer G d = E := by
  have hle : ∀ {c : PowerClass G}, c.Meets E → E ≤ stabilizer G c := by
    rintro _ ⟨h, hh, rfl⟩ g hg
    rw [mem_stabilizer_iff, PowerClass.smul_mk, (hE.commute hg hh).eq, mul_inv_cancel_right]
  obtain ⟨v, hv⟩ := hT.exists_stabilizer_le hc
  obtain ⟨w, hw⟩ := hT.exists_stabilizer_le hd
  have hvw : v ≠ w := by
    rintro rfl
    exact hcd (hT.eq_of_stabilizer_le hc hd hv hw)
  refine le_antisymm (fun g hg => hE.mem fun k hk => ?_) (le_inf (hle hcE) (hle hdE))
  exact (commute_of_fix_two hT.isTree hT.adj_smul hT.commute hvw (hv (hle hcE hk))
    (hw (hle hdE hk)) (hv hg.1) (hw hg.2))

/-- **The torus between two Seifert pieces** of a toral manifold. -/
theorem IsToral.stabilizer_inf_eq {X : ClosedOrientedManifold 3} (h : IsToral X) {x : X.carrier}
    {c d : PowerClass (FundamentalGroup X.carrier x)} (hc : IsFibreClass c) (hd : IsFibreClass d)
    (hcd : c ≠ d) {E : Subgroup (FundamentalGroup X.carrier x)} (hE : IsFlat E) (hcE : c.Meets E)
    (hdE : d.Meets E) : stabilizer (FundamentalGroup X.carrier x) c ⊓
      stabilizer (FundamentalGroup X.carrier x) d = E := by
  have := h.connectedSpace
  obtain ⟨F, hF⟩ := h.exists_isInnerTorus
  obtain ⟨V, _, T, s, hT, -, -⟩ := hasFibreTree_of_isInnerTorus ⟨X.orientation⟩ h.isIrreducible hF x
  exact hT.stabilizer_inf_eq hc hd hcd hE hcE hdE

section Piece

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}
  {M : ConnectedComponents S.carrier → Type} {J : Type} {s t : J → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} (U : UnionMarks marks W) {x y : Bool}
  {a : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h : (A x).IsUnionAlong (A y) a b X i j)

/-- **The dart of a solid piece** at a flat, as a free piece. -/
theorem UnionMarks.exists_dart (hi : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    {K : Subgroup (FundamentalGroup X.carrier (unionLeft h (W x).base))} (hK : IsLatticeGroup K)
    {E : Subgroup (FundamentalGroup (A x).carrier (W x).base)}
    (hE : IsFlat (E.map (FundamentalGroup.map (unionLeft h) _)))
    (hEK : E.map (FundamentalGroup.map (unionLeft h) _) ≤ K) {w : Bool → (W x).Pt}
    (hw : (U.mark (isPart_left h) (w false)).IsRigid K)
    (hw' : (U.mark (isPart_left h) (w true)).IsAt (E.map (FundamentalGroup.map (unionLeft h) _)))
    (hfree : (W x).IsFree w) :
    ∃ (T₀ : Subgroup K) (hT₀ : IsFlat T₀)
      (p : (U.freePieces (PieceKind.dart K hK T₀ hT₀).pieces h).Pt),
        range (fun q => (U.freePieces (PieceKind.dart K hK T₀ hT₀).pieces h).val q p) = E ∧
          ∀ o, (U.freePieces (PieceKind.dart K hK T₀ hT₀).pieces h).op o p = w o := by
  have hr : K.subtype.range = K := K.range_subtype
  have hmap : ((E.map (FundamentalGroup.map (unionLeft h) _)).comap K.subtype).map K.subtype =
      E.map (FundamentalGroup.map (unionLeft h) _) := Subgroup.map_comap_eq_self (hEK.trans hr.ge)
  choose v hvE hv using fun q : (E.map (FundamentalGroup.map (unionLeft h) _)).comap K.subtype =>
    q.2
  refine ⟨_, hE.comap K.subtype_injective (hEK.trans hr.ge),
    ⟨(⟨(K.subtype, fun o => U.mark (isPart_left h) (w o)), ⟨⟨K.subtype_injective, ?_⟩, ?_⟩, ?_⟩,
      w, v), fun _ => rfl, fun q => (hv q).symm, hfree⟩, ?_, fun _ => rfl⟩
  · obtain ⟨hK, -⟩ := hw
    exact hr.symm ▸ hK.isRigidPiece
  · exact hr.symm ▸ hw
  · exact (congrArg (Mark.IsAt · _) hmap).mpr hw'
  · refine Set.Subset.antisymm (range_subset_iff.2 hvE) fun e he => ?_
    exact ⟨⟨⟨_, hEK ⟨e, he, rfl⟩⟩, e, he, rfl⟩, hi (hv _)⟩

/-- **The torus between two fibre classes** as a free piece. -/
theorem UnionMarks.exists_torus (hi : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    {E : Subgroup (FundamentalGroup (A x).carrier (W x).base)}
    (e : E ≃* Multiplicative (ℤ × ℤ)) {p : Bool → FundamentalGroup (A x).carrier (W x).base}
    (hp : ∀ o, p o ∈ E) {w : Bool → (W x).Pt}
    (hw : ∀ o, (U.mark (isPart_left h) (w o)).IsFibre (FundamentalGroup.map (unionLeft h) _ (p o)))
    (hne : PowerClass.mk (FundamentalGroup.map (unionLeft h) _ (p false)) ≠
      .mk (FundamentalGroup.map (unionLeft h) _ (p true)))
    (hE : stabilizer (FundamentalGroup X.carrier (unionLeft h (W x).base))
        (PowerClass.mk (FundamentalGroup.map (unionLeft h) _ (p false))) ⊓
      stabilizer (FundamentalGroup X.carrier (unionLeft h (W x).base))
        (PowerClass.mk (FundamentalGroup.map (unionLeft h) _ (p true))) =
      E.map (FundamentalGroup.map (unionLeft h) _)) (hfree : (W x).IsFree w) :
    ∃ (m n : ℤ) (q : (U.freePieces (PieceKind.torus m n).pieces h).Pt),
      range (fun k => (U.freePieces (PieceKind.torus m n).pieces h).val k q) = E ∧
        ∀ o, (U.freePieces (PieceKind.torus m n).pieces h).op o q = w o := by
  have h1 : p false ≠ 1 := fun e => by
    obtain ⟨hc, -⟩ := hw false
    exact hc.ne_one (by rw [e, map_one])
  obtain ⟨τ, m, n, hτ, rfl, h2, h3⟩ := exists_framing e (hp false) (hp true) h1
  have h4 : PowerClass.mk (FundamentalGroup.map (unionLeft h) (W x).base (τ (.ofAdd (1, 0)))) =
      .mk (FundamentalGroup.map (unionLeft h) _ (p false)) := congrArg (PowerClass.map _) h2
  have h5 : PowerClass.mk (FundamentalGroup.map (unionLeft h) (W x).base (τ (.ofAdd (m, n)))) =
      .mk (FundamentalGroup.map (unionLeft h) _ (p true)) := congrArg (fun g => PowerClass.mk
      (FundamentalGroup.map (unionLeft h) (W x).base g)) h3
  have key : ∀ {g k : FundamentalGroup X.carrier (unionLeft h (W x).base)} {v : Mark _},
      PowerClass.mk g = .mk k → v.IsFibre k → v.IsFibre g := by
    rintro g k v e ⟨hc, rfl⟩
    exact ⟨e ▸ hc, by simp only [e]⟩
  have h6 := key h4 (hw false)
  have h7 := key h5 (hw true)
  rw [← h4, ← h5] at hne hE
  exact ⟨m, n, ⟨(⟨((FundamentalGroup.map (unionLeft h) _).comp τ,
    fun o => U.mark (isPart_left h) (w o)), ⟨hi.comp hτ, h6.choose, h7.choose, hne,
      (MonoidHom.range_comp _ _).trans hE.symm⟩, h6, h7⟩, w, τ), fun _ => rfl, fun _ => rfl, hfree⟩,
    rfl, fun _ => rfl⟩

end Piece

end UniversalPairing
