import Canon.Clasper.PureBraid.Proofs
import Canon.Clasper.Vassiliev.Proofs
import Canon.Lemmas.Links2.Proofs.Braid.GammaEquivalence
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PureInsertion
import Canon.Lemmas.Links2.Proofs.SlicedTangle.ShortCircuit
import Canon.Lemmas.Links3.Proofs.Braid.ShortCircuitClosure
import Canon.Lemmas.Links3.Proofs.Clasper.PureBraidEquivalence
import Canon.Lemmas.Links3.Proofs.Clasper.VassilievFiltration

/-!
# Stanford's equivalence of knots, in space and on diagrams

Two knots in space are `P'_n`-equivalent when commutators of pure braids can be put into a cylinder,
`Clasper.Link.PEquivalentUpToIsotopy`.  They are `γ_n`-equivalent when they are short-circuit
closures of pure braids that agree modulo the `n`-th term of the lower central series,
`Braid.GammaEquivalent`.  On diagrams there is `Published2.LayeredTangle.PEquivalent`.  All these
relations are the same.

## Main results

* `Published3.Links.pEquivalentUpToIsotopy_iff_gammaEquivalent`: the two relations in space.
* `Published3.Links.pEquivalentUpToIsotopy_iff_pEquivalent`: knots and their diagrams.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links

open Canon (ProperLink ProperLinkType)
open Published2.Links

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {P : Fin 0 × Bool → V} {γ γ' : Clasper.Link (𝓡 3) V P 1}

/-- Links that run through the curves of two links of the proofs with the types of two knots are
isotopic to these knots. -/
theorem equivalent_of_knotType {L : ProperLink (𝓡 3) V 1 0} (h : SameCurves γ.curves L.circle L.arc)
    (h' : ProperLinkType.knotType L.type = γ'.toLink.toPeriodOneKnot.type) : γ'.Equivalent γ := by
  refine Clasper.Link.equivalent_of_isotopic_toLink
    (Knot.Link.type_toPeriodOneKnot_eq_iff.1 (h'.symm.trans ?_))
  rw [← type_closedLink h]
  exact ProperLinkType.knotType_type rfl

/-- Knots in space that are `V_k`-equivalent have the same Vassiliev invariants of order at most
`k`. -/
theorem eq_of_vEquivalent {o : Manifold.Orientation (𝓡 3) V} {k : ℕ} (h : γ.VEquivalent o k γ')
    {A : Type*} [AddCommGroup A] {v : Knot.Link (𝓡 3) V 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE k v) : v γ.toLink = v γ'.toLink := by
  let φ : Quot (Clasper.Link.Equivalent (I := 𝓡 3) (M := V) (P := P) (c := 1)) → A :=
    Quot.lift (fun δ => v δ.toLink) fun _ _ h => hv.1 _ _ h.isotopic_toLink
  have hle : Clasper.Link.vassilievFiltration o γ (k + 1) ≤ (FreeAbelianGroup.lift φ).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, _, _, R, hF, -, hR, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, FreeAbelianGroup.lift_apply_of, φ]
    exact Clasper.sum_sign_smul_eq_zero_of_isVassilievOfOrderLE k.lt_succ_self hF.2.1
      (fun u => (hF.2.2 u).1) (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) (hF.2.2 0).2.1.2.2 hR hv
  have h₁ : FreeAbelianGroup.lift φ _ = 0 := hle h
  rwa [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero] at h₁

/-- **`P'_n`-equivalence of knots in space is `γ_n`-equivalence.** -/
theorem pEquivalentUpToIsotopy_iff_gammaEquivalent {n : ℕ} :
    γ.PEquivalentUpToIsotopy n γ' ↔ Braid.GammaEquivalent n γ.toLink γ'.toLink := by
  constructor
  · have key : ∀ m, γ.PEquivalentUpToIsotopy (m + 1) γ' →
        Braid.GammaEquivalent (m + 1) γ.toLink γ'.toLink := fun m h => by
      let T : Manifold3.Oriented (𝓡 3) V :=
        { orientation := .euclidean 3
          finrank_eq_three := finrank_euclideanSpace_fin
          t2Space := inferInstance
          secondCountableTopology := inferInstance }
      exact GammaEquivalence.gammaEquivalent_succ_iff.2 fun _ _ _ =>
        eq_of_vEquivalent (Clasper.Link.CEquivalent.vEquivalent_proved T m
          ((Clasper.Link.cEquivalent_iff_pEquivalent_proved T γ γ' m.succ_pos).2 h))
    cases n with
    | zero => exact key 0
    | succ m => exact key m
  · intro h
    rw [← GammaEquivalence.gammaEquiv_iff] at h
    obtain h | ⟨L, L', hL, hL', h⟩ := h.exists_isPkPrimeEquivalent
    · exact (Clasper.Link.equivalent_of_isotopic_toLink
        (Knot.Link.type_toPeriodOneKnot_eq_iff.1 h)).pEquivalentUpToIsotopy n
    · obtain ⟨P', δ, δ', hδ, hδ', h⟩ :=
        (isPkPrimeEquivalent_iff (hasBoundaryFunctions_boundaryless (𝓡 3) V) _ L L').1 h
      obtain rfl : P = P' := Subsingleton.elim _ _
      obtain ⟨hE, m, b, hb, δ₀, δ₀', β, i, h₀, h₀', h⟩ := h
      exact ⟨hE, m, b, hb, δ₀, δ₀', β, i, (equivalent_of_knotType hδ hL).trans h₀,
        (equivalent_of_knotType hδ' hL').trans h₀', h⟩

section Diagrams

open Canon (TangleEnd)
open Canon.SlicedTangle (Slice NoCoupon GammaChange downEnd upEnd closeLong shortCircuitWord)
open Canon.BraidGroup (ofWord)
open Diagram.Layered (Layer IsPath)
open Diagram.Layered.Piece (cup cap)
open Published2.LayeredTangle (PEquivalent shortCircuit IsIsotopic)
open Published2.Links.SlicedTangle

universe w

variable {Λ : Type w} {τ : Λ → Λ} {φ : TangleEnd Unit ≃ Λ} {k l n : ℕ}
  {v : List (Fin (2 * k + 1 - 1) × Bool)} {w : List (Fin (2 * l + 1 - 1) × Bool)}

/-- A knot that is the short-circuit closure of a braid has the closed word of each word of the
braid. -/
theorem hasWord_of_isShortCircuitClosure {K : Knot.Link (𝓡 3) V 1}
    {hv : Braid.BraidGroup.mk _ (FreeGroup.mk v) ∈ Braid.PureBraidGroup (2 * k + 1)}
    (h : Braid.IsShortCircuitClosure (.of k ⟨_, hv⟩) K) :
    ofWord v ∈ Canon.BraidGroup.pureBraidGroup (2 * k + 1) ∧
      K.toPeriodOneKnot.HasWord (closeLong (shortCircuitWord v)) := by
  have h₁ := (ShortCircuitClosure.isKnotShortCircuitClosure_iff ⟨_, hv⟩ K).2 h
  rw [Braid.groupEquiv_mk] at h₁
  obtain ⟨u, hu, h₂⟩ := (Canon.BraidGroup.isKnotShortCircuitClosure_iff h₁.1).1 h₁
  exact ⟨h₁.1, h₂.congr (Canon.SlicedTangle.plainIsotopic_closeLong
    (Canon.SlicedTangle.plainIsotopic_shortCircuitWord_congr (hu.symm ▸ h₁.1) hu))⟩

/-- Isotopic diagrams have the same `P'_n`-equivalent diagrams. -/
theorem pEquivalent_congr
    {D D' E E' : {A : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] A []}}
    (h : IsIsotopic D E) (h' : IsIsotopic D' E') (hE : PEquivalent n E E') :
    PEquivalent n D D' := by
  obtain ⟨F, F', m, t, u, A, B, hF, hF', hu⟩ := hE
  exact ⟨F, F', m, t, u, A, B, .trans _ _ _ h hF, .trans _ _ _ h' hF', hu⟩

variable (e : (Σ s t, NoCoupon Unit s t) ≃ PEmpty.{1}) (hτ : ∀ a, φ a.flip = τ (φ a))
include e hτ

/-- The closed word of a braid, read in layers, is isotopic to the official diagram of the
short-circuit closure, closed up round the left. -/
theorem isIsotopic_closeLong (hv : ofWord v ∈ Canon.BraidGroup.pureBraidGroup (2 * k + 1))
    {D D' : {A : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] A []}}
    (hD : D.1 = (closeLong (shortCircuitWord v)).map (layerEquiv φ e))
    (hD' : D'.1 = ([], cup (φ upEnd), []) :: ((shortCircuit τ (φ downEnd) v).map
      (Layer.whisker [φ upEnd] []) ++ [([], cap (φ downEnd), [])])) : IsIsotopic D D' := by
  have hd : τ (φ upEnd) = φ downEnd := (hτ upEnd).symm
  have hu : τ (φ downEnd) = φ upEnd := (hτ downEnd).symm
  obtain ⟨h₁, h₂, h⟩ := LayeredIsotopy.Generated.inside (p := [φ upEnd]) (q := [])
    (B := [([], cup (φ upEnd), [])]) (C := [([], cap (φ downEnd), [])]) (w := []) (w' := [])
    (regularIsotopic_shortCircuit e hτ hv)
    (by simp [IsPath, Layer.dom, Layer.cod, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod,
      cup, hd])
    (by simp [IsPath, Layer.dom, Layer.cod, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod,
      cap, hu])
  have h₃ : D = ⟨_, h₁⟩ := Subtype.ext <| by
    rw [hD, closeLong, List.map_cons, List.map_append, map_layerEquiv_whisker]
    rfl
  have h₄ : D' = ⟨_, h₂⟩ := Subtype.ext (by rw [hD']; simp)
  exact h₃ ▸ h₄ ▸ h.mono fun _ _ => Or.inl

/-- **`P'_n`-equivalence of knots in space is that of their diagrams**: for the short-circuit
closures of two pure braids, closed up round the left. -/
theorem pEquivalentUpToIsotopy_iff_pEquivalent
    {hv : Braid.BraidGroup.mk _ (FreeGroup.mk v) ∈ Braid.PureBraidGroup (2 * k + 1)}
    {hw : Braid.BraidGroup.mk _ (FreeGroup.mk w) ∈ Braid.PureBraidGroup (2 * l + 1)}
    (h : Braid.IsShortCircuitClosure (.of k ⟨_, hv⟩) γ.toLink)
    (h' : Braid.IsShortCircuitClosure (.of l ⟨_, hw⟩) γ'.toLink)
    {D D' : {A : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] A []}}
    (hD : D.1 = ([], cup (φ upEnd), []) :: ((shortCircuit τ (φ downEnd) v).map
      (Layer.whisker [φ upEnd] []) ++ [([], cap (φ downEnd), [])]))
    (hD' : D'.1 = ([], cup (φ upEnd), []) :: ((shortCircuit τ (φ downEnd) w).map
      (Layer.whisker [φ upEnd] []) ++ [([], cap (φ downEnd), [])])) :
    γ.PEquivalentUpToIsotopy n γ' ↔ PEquivalent n D D' := by
  obtain ⟨hv, hγ⟩ := hasWord_of_isShortCircuitClosure h
  obtain ⟨hw, hγ'⟩ := hasWord_of_isShortCircuitClosure h'
  rw [pEquivalentUpToIsotopy_iff_gammaEquivalent, ← GammaEquivalence.gammaEquiv_iff,
    Canon.GammaEquiv.iff_gammaChange]
  trans GammaChange n (closeLong (shortCircuitWord v)) (closeLong (shortCircuitWord w))
  · refine ⟨fun ⟨a, b, ha, hb, hab⟩ => ?_, fun h => ⟨_, _, hγ, hγ', h⟩⟩
    exact ((GammaChange.refl (hγ.plainIsotopic ha (Canon.Link.isIsotopic_refl _))).trans hab).trans
      (GammaChange.refl (hb.plainIsotopic hγ' (Canon.Link.isIsotopic_refl _)))
  rw [gammaChange_iff e hτ]
  constructor
  · rintro ⟨E, E', hE, hE', h⟩
    exact pEquivalent_congr (.symm _ _ (isIsotopic_closeLong e hτ hv hE hD))
      (.symm _ _ (isIsotopic_closeLong e hτ hw hE' hD')) h
  · intro h
    have key : ∀ {K : Canon.Knot} {W : List (Slice Unit (NoCoupon Unit))}, K.HasWord W →
        IsPath τ PEmpty.elim PEmpty.elim [] (W.map (layerEquiv φ e)) [] := fun hK =>
      (isPath_map_layerEquiv hτ (fun p => (e p).elim) fun p => (e p).elim).2
        (hK.plainIsotopic hK (Canon.Link.isIsotopic_refl _)).1
    exact ⟨⟨_, key hγ⟩, ⟨_, key hγ'⟩, rfl, rfl, pEquivalent_congr
      (isIsotopic_closeLong e hτ hv rfl hD) (isIsotopic_closeLong e hτ hw rfl hD') h⟩

end Diagrams

end Published3.Links
