import Canon.Lemmas.Links2.GluingFlip.Moves
import Canon.Lemmas.Links2.Proofs.GluedTetrahedra.FacePairing
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped

/-!
# Bistellar flips in a triangulated space

The proofs about spines flip a triangulation of a space by glued tetrahedra.  They have their own
tetrahedra of a flip, the gluing after it, the triangulation after it, and the new tetrahedra in it.
On the face pairings of the triangulations these are the official patches and the official flips.

## Main results

* `Published2.Links.GluingFlip.patchEquiv`: the two notions of a patch.
* `Published2.Links.GluingFlip.exists_isFlip_iff`: the gluings after a flip.
* `Published2.Links.GluingFlip.isFlip_reverse`: the triangulation after a flip, and the way back.
-/

open Equiv TuraevViro SpineCalculus Published2.FacePairing Published2.GluingFlip

noncomputable section

namespace Published2.Links.GluingFlip

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {P : Finset (Fin 5)}

/-- An order of the four names other than `p` gives names to the vertices of a tetrahedron. -/
def nameEquiv (p : Fin 5) : Perm (Fin 4) ≃ (Fin 4 ≃ {v : Fin 5 // v ≠ p}) :=
  (Equiv.refl _).equivCongr (finSuccAboveEquiv p)

/-- These are the names of the proofs. -/
theorem coe_nameEquiv (p : Fin 5) (π : Perm (Fin 4)) (a : Fin 4) :
    (nameEquiv p π a : Fin 5) = Flip.name p π a :=
  rfl

/-- The map of the vertices between two tetrahedra of a patch. -/
theorem exchange_nameEquiv (p q : Fin 5) (π ρ : Perm (Fin 4)) :
    exchange (nameEquiv p π) (nameEquiv q ρ) = Flip.corr p q π ρ :=
  (eq_exchange fun c => Flip.name_corr p q π ρ c).symm

variable (T P) in
/-- **Patches of a triangulation.**  The tetrahedra of a flip in the sense of the proofs are the
same as an official patch of the face pairing of the triangulation: the same tetrahedra stand for
the same facets of the 4-simplex, and their vertices have the same names. -/
def patchEquiv : Flip.Patch T P ≃ GluingFlip.Patch (facePairing T) P where
  toFun X :=
    { tetrahedron := ⟨X.tet, X.tet_injective⟩
      name := fun i => nameEquiv i (X.order i)
      glued := fun i j a ha => by
        have hij : i ≠ j := fun h => Flip.name_ne i (X.order i) a (ha.trans (congrArg _ h.symm))
        have h : Flip.place i (X.order i) j = a := by
          rw [← ha, coe_nameEquiv, Flip.place_name]
        obtain ⟨h1, h2⟩ := X.glue i j hij
        rw [h] at h1 h2
        exact ⟨congrArg Prod.fst h1, fun c => (congrArg (fun φ : Perm (Fin 4) =>
          Flip.name j (X.order j) (φ c)) h2).trans (Flip.name_corr _ _ _ _ c)⟩ }
  invFun p :=
    { tet := p.tetrahedron
      tet_injective := p.tetrahedron.injective
      order := fun i => (nameEquiv i).symm (p.name i)
      glue := fun i j hij => by
        have h (i : P) : nameEquiv i ((nameEquiv i).symm (p.name i)) = p.name i :=
          (nameEquiv i).apply_symm_apply _
        have ha : (p.name i (Flip.place i ((nameEquiv i).symm (p.name i)) j) : Fin 5) = j := by
          rw [← h i, coe_nameEquiv, h i]
          exact Flip.name_place _ (Subtype.coe_injective.ne hij.symm)
        have hp := GluingFlip.Patch.partner_eq ha
        rw [← h i, ← h j, exchange_nameEquiv, h i] at hp
        refine ⟨hp.1.trans (Prod.ext rfl ?_), hp.2⟩
        exact Flip.corr_place _ _ (Subtype.coe_injective.ne hij) }
  left_inv X := by
    obtain ⟨tet, htet, order, h⟩ := X
    simp
  right_inv p := by
    obtain ⟨tet, name, h⟩ := p
    simp

variable (X : Flip.Patch T P) (ord : ↥Pᶜ → Perm (Fin 4))

/-- A side that takes the place of another one officially does so in the proofs. -/
private theorem corresp_of_takesPlace {L : TetrahedralGluing X.NewTet}
    {q : GluingFlip.Patch L Pᶜ} (hq : ∀ j, q.tetrahedron j = .inr j)
    (hq' : ∀ j, q.name j = nameEquiv j (ord j))
    {e : {t // t ∉ Set.range (patchEquiv T P X).tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron}}
    (he : ∀ t, (e t : X.NewTet) = .inl t) {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4}
    {φ : Perm (Fin 4)} (h : TakesPlace (patchEquiv T P X) q e 1 x y φ) : X.Corresp ord x y φ := by
  obtain ⟨t, a⟩ := x
  obtain ⟨s, b⟩ := y
  obtain ⟨rfl, ⟨ht, rfl, rfl⟩ | ⟨i, j, rfl, rfl, ha, hφ⟩⟩ := h
  · dsimp only
    rw [he]
    exact .keep ⟨t, ht⟩ a
  · rw [hq'] at hφ
    obtain rfl : φ = Flip.corr i j (X.order i) (ord j) :=
      (eq_exchange (n := nameEquiv i (X.order i)) hφ).trans (exchange_nameEquiv _ _ _ _)
    obtain rfl : Flip.place i (X.order i) j = a := by
      rw [← ha]
      exact Flip.place_name _ _ _
    dsimp only
    rw [hq, Flip.corr_place _ _ (Flip.Patch.coe_ne i j)]
    exact .flip i j

/-- A gluing of the new tetrahedra that is made as in the proofs arises by an official flip. -/
private theorem isFlip_of_glueTo (hP : P.Nonempty) (hQ : Pᶜ.Nonempty)
    {L : TetrahedralGluing X.NewTet}
    (hL : ∀ {y y' φ}, X.GlueTo ord y y' φ → L.partner y = y' ∧ L.vertexMap y = φ)
    {q : GluingFlip.Patch L Pᶜ} (hq : ∀ j, q.tetrahedron j = .inr j)
    (hq' : ∀ j, q.name j = nameEquiv j (ord j)) : IsFlip (patchEquiv T P X) q := by
  have hr : Set.range q.tetrahedron = Set.range .inr := congrArg Set.range (funext hq)
  exact ⟨hP, hQ, isCompl_compl, ofBijective _ (bijective_outside q.tetrahedron hr), 1,
    fun x y φ y' φ' h h' => hL (.outer (corresp_of_takesPlace X ord hq hq' (fun _ => rfl) h)
      (corresp_of_takesPlace X ord hq hq' (fun _ => rfl) h'))⟩

/-- The new tetrahedra in the gluing after a flip. -/
def newPatch : GluingFlip.Patch (X.flipGluing ord) Pᶜ where
  tetrahedron := ⟨Sum.inr, Sum.inr_injective⟩
  name j := nameEquiv j (ord j)
  glued i j a ha := by
    have hij : i ≠ j := fun h => Flip.name_ne i (ord i) a (ha.trans (congrArg _ h.symm))
    obtain ⟨h1, h2⟩ := X.flipGluing_eq ord (.inner i j hij)
    rw [show Flip.place i (ord i) j = a by rw [← ha, coe_nameEquiv, Flip.place_name]] at h1 h2
    refine ⟨congrArg Prod.fst h1, fun c => ?_⟩
    change (nameEquiv j (ord j) ((X.flipGluing ord).vertexMap (.inr i, a) c) : Fin 5) = _
    rw [h2]
    exact Flip.name_corr _ _ _ _ c

/-- **The gluing after a flip.**  The gluing after a flip in the sense of the proofs arises by the
official bistellar flip that replaces the old tetrahedra by the new ones, whatever orders are chosen
for the vertices of the new tetrahedra.  A flip takes place only if there are old and new ones. -/
theorem isFlip_newPatch (hP : P.Nonempty) (hQ : Pᶜ.Nonempty) :
    IsFlip (patchEquiv T P X) (newPatch X ord) :=
  isFlip_of_glueTo X ord hP hQ (X.flipGluing_eq ord) (fun _ => rfl) fun _ => rfl

/-- **The gluings after a flip.**  The gluings that arise from the face pairing of a triangulation
by an official bistellar flip of a patch are exactly those isomorphic to the gluing that the proofs
construct. -/
theorem exists_isFlip_iff (hP : P.Nonempty) (hQ : Pᶜ.Nonempty) {σ : Type*}
    {L : TetrahedralGluing σ} :
    (∃ q : GluingFlip.Patch L Pᶜ, IsFlip (patchEquiv T P X) q) ↔ (X.flipGluing ord).IsIso L :=
  ⟨fun ⟨_, h⟩ => (isFlip_newPatch X ord hP hQ).isIso h, fun ⟨E, π, h⟩ =>
    ⟨_, (isFlip_newPatch X ord hP hQ).map E π h⟩⟩

variable [T2Space M] (hI : ∀ t a, ¬ T.ideal t a) (hP : P.Nonempty) (hQ : Pᶜ.Nonempty)

/-- The face pairing of the triangulation after a flip is the gluing after the flip. -/
theorem facePairing_flipped : facePairing (X.flipped ord hI hP hQ) = X.flipGluing ord :=
  gluing_ext fun f => X.glue_flipped ord hI hP hQ (X.glueTo_partnerData ord f)

/-- **The triangulation after a flip, and the way back.**  The triangulation of the same space after
a flip in the sense of the proofs arises by the official bistellar flip that replaces the old
tetrahedra by the new ones.  The patch at which the proofs flip back consists of these new
tetrahedra. -/
theorem isFlip_reverse :
    IsFlip (patchEquiv T P X) (patchEquiv _ _ (X.reverse ord hI hP hQ)) :=
  isFlip_of_glueTo X ord hP hQ (X.glue_flipped ord hI hP hQ) (fun _ => rfl) fun _ => rfl

end Published2.Links.GluingFlip
