/-
Reidemeister moves of a tangle diagram code give equivalences of all the cubes of closures that
commute with the actions of the arc algebras.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ActionMatrix
import Canon.Lemmas.Khovanov.ArcAlgebra.BigonEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.CurlEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.FamilyEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.RelabelEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.TriangleEquiv

/-!
# Moves and the cubes of all closures

For a relabelling, a curl, a bigon and a triangle move between two tangle diagram codes the cubes
of their closures by all pairs of matchings are naturally equivalent, with the known shifts of
degree and height: the equivalences commute with every local family of maps that commutes with
the saddles.

## Main results

* `KhovanovArc.naturallyEquivalent_of_relabel`, `KhovanovArc.naturallyEquivalent_of_curl`,
  `KhovanovArc.naturallyEquivalent_of_bigon`, `KhovanovArc.naturallyEquivalent_of_triangle`.
-/

open Function TangleB Homology KhovanovB KhovanovB.CubeFace

namespace KhovanovArc

variable {m n : ℕ} {D D' : PD (2 * n) (2 * m)}

/-- Equivalences that move neither degree nor height and commute with all actions are natural
equivalences without shifts. -/
theorem NaturallyEquivalent.of_intertwines_zero
    (E : ∀ p : Matching n × Matching m, LabelledHtpyEquiv (arcCube D' p.1 p.2).mat
      (arcCube D p.1 p.2).mat CubeDegree.qDegree CubeDegree.qDegree CubeDegree.height
      CubeDegree.height)
    (h : ∀ (a a' : Matching n) (c c' : Matching m)
      (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
        (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ),
      IsLocalMap κ → IsSaddleNatural κ →
        LabelledHtpyEquiv.Intertwines (E (a, c)) (E (a', c')) (actionMatrix κ D')
          (actionMatrix κ D)) :
    NaturallyEquivalent D' D 0 0 := by
  refine .of_intertwines (fun p => (E p).trans (LabelledHtpyEquiv.ofScaleEquiv (Equiv.refl _)
    (fun _ => 1) (fun _ _ => by simp) (fun _ => (add_zero _).symm) fun _ => (add_zero _).symm))
    fun a a' c c' κ h₁ h₂ => (h a a' c c' κ h₁ h₂).trans
      (LabelledHtpyEquiv.Intertwines.ofScaleEquiv fun _ _ => by simp)

/-- Codes without crossings that differ by a relabelling are equal. -/
theorem eq_of_relabel_of_isEmpty {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.toRaw.ErasesVia [] D.toRaw f r) (hD' : D'.numCrossings = 0) : D = D' := by
  obtain ⟨N, edge, ee, en, ov, l, pl⟩ := D
  obtain ⟨N', edge', ee', en', ov', l', pl'⟩ := D'
  dsimp only at hD'
  subst hD'
  obtain rfl : N = 0 := Nat.eq_zero_of_not_pos fun hN => (f ⟨0, hN⟩).elim0
  obtain rfl : l = l' := by
    have h1 := h.1
    rw [RawPD.closedStrands_nil] at h1
    exact h1
  obtain rfl : ov = ov' := funext fun c => c.elim0
  obtain rfl : edge = edge' := by
    funext d
    rcases d with x | x
    · exact x.1.elim0
    · have h1 := h.2.2.2.1 (Sum.inr x)
      rcases hex : edge (Sum.inr x) with y | y
      · exact y.1.elim0
      · simp only [RawPD.straightened, PD.toRaw, RawPD.dartMap, hex] at h1
        exact h1.symm
  rfl

/-- **A relabelling** gives equivalences of all cubes that keep degree and height and commute
with all actions. -/
theorem naturallyEquivalent_of_relabel {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.toRaw.ErasesVia [] D.toRaw f r) : NaturallyEquivalent D' D 0 0 := by
  rcases Nat.eq_zero_or_pos D'.numCrossings with h0 | hpos
  · obtain rfl := eq_of_relabel_of_isEmpty h h0
    exact .of_intertwines_zero (fun p => LabelledHtpyEquiv.refl _ _ _)
      fun a a' c c' κ _ _ => LabelledHtpyEquiv.Intertwines.refl _ _ _
  let z : Fin D.loops → D'.Crossing × ZMod 4 := fun _ => (⟨0, hpos⟩, 0)
  have hf : Bijective f :=
    ⟨h.2.1, fun c => by_contra fun hc => List.not_mem_nil ((h.2.2.1 c).2 fun x hx => hc ⟨x, hx⟩)⟩
  obtain ⟨E, hE⟩ := CircleCube.exists_equiv_of_isFace_bijective
    (fun p : Matching n × Matching m => arcCube D p.1 p.2) (fun p => arcCube D' p.1 p.2) hf
    (φ := fun _ => RawPD.pointMap (D := D.toRaw) (D' := D'.toRaw) f r z)
    fun p => isFace_arcCube_of_relabel h (fun _ => false) z p.1 p.2
  exact .of_intertwines_zero E fun a a' c c' κ hκ _ => hE (a, c) (a', c') _ _ stateMatrix_supported
    (hκ.actionMatrix_lift (isFace_arcCube_of_relabel h (fun _ => false) z a c)
      (isFace_arcCube_of_relabel h (fun _ => false) z a' c') (pointMap_endPoint f r z))

/-- **A curl** gives equivalences of all cubes that move degree and height as a curl does and
commute with all actions. -/
theorem naturallyEquivalent_of_curl {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    {d : D'.Crossing × ZMod 4} (hd : D'.edge (Sum.inl d) = Sum.inl (D'.toRaw.rot d))
    (h : D'.toRaw.ErasesVia [d.1] D.toRaw f r) :
    NaturallyEquivalent D' D (if D'.toRaw.isOver d then 2 else -1)
      (if D'.toRaw.isOver d then 1 else 0) := by
  obtain ⟨E, hE⟩ := CircleCube.exists_equiv_of_isCurl
    (fun p : Matching n × Matching m => arcCube D p.1 p.2) (fun p => arcCube D' p.1 p.2)
    fun p => isCurl_arcCube hd h p.1 p.2
  exact .of_intertwines E fun a a' c c' κ hκ hn => hE (a, c) (a', c') _ _ hn.actionMatrix_comm
    stateMatrix_supported
    (hκ.small_of_isCurl (isCurl_arcCube hd h a c) (isCurl_arcCube hd h a' c')
      (endPoint_notMem_curlPoints d))
    (hκ.actionMatrix_lift ((isCurl_arcCube hd h a c).faceO (arcCube D' a c).ms)
      ((isCurl_arcCube hd h a' c').faceO (arcCube D' a' c').ms) fun e => rfl)

/-- **A bigon** gives equivalences of all cubes that move degree and height by one and commute
with all actions. -/
theorem naturallyEquivalent_of_bigon {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    {p q : D'.Crossing × ZMod 4} (hne : p.1 ≠ q.1)
    (hab : D'.edge (Sum.inl (D'.toRaw.rot p)) = Sum.inl q)
    (hba : D'.edge (Sum.inl (D'.toRaw.rot q)) = Sum.inl p) (hop : D'.toRaw.isOver p = true)
    (hoq : D'.toRaw.isOver q = false) (h : D'.toRaw.ErasesVia [p.1, q.1] D.toRaw f r) :
    NaturallyEquivalent D' D 1 1 := by
  obtain ⟨z, hz⟩ := exists_isBigon_arcCube hne hab hba hop hoq h
  have hlist : ∀ c : D'.Crossing, c = p.1 ∨ c = q.1 → ¬∃ x, f x = c := fun c hc ⟨x, hx⟩ =>
    (h.2.2.1 c).1 (List.mem_cons.2 (hc.imp id List.mem_singleton.2)) x hx
  have hFa : ∀ s, RawPD.extendState (D := D.toRaw) (D' := D'.toRaw) f (D'.toRaw.bigonState p) s
      p.1 = false := fun s => by
    refine (Function.extend_apply' _ _ _ (hlist p.1 (Or.inl rfl))).trans ?_
    show (!decide ((p.1 : D'.Crossing) = p.1)) = false
    simp
  have hFb : ∀ s, RawPD.extendState (D := D.toRaw) (D' := D'.toRaw) f (D'.toRaw.bigonState p) s
      q.1 = true := fun s => by
    refine (Function.extend_apply' _ _ _ (hlist q.1 (Or.inr rfl))).trans ?_
    show (!decide ((q.1 : D'.Crossing) = p.1)) = true
    simp [hne.symm]
  have hcases : ∀ c : D'.Crossing, c = p.1 ∨ c = q.1 ∨ ∃ x, f x = c := fun c => by
    by_cases hx : ∃ x, f x = c
    · exact Or.inr (Or.inr hx)
    · have := (h.2.2.1 c).2 fun x e => hx ⟨x, e⟩
      exact (List.mem_cons.1 this).elim Or.inl fun e => Or.inr (Or.inl (List.mem_singleton.1 e))
  obtain ⟨E, hE⟩ := CircleCube.exists_equiv_of_isBigon
    (fun i : Matching n × Matching m => arcCube D i.1 i.2) (fun i => arcCube D' i.1 i.2)
    (fun i => (hz i.1 i.2).1) (fun i => (hz i.1 i.2).2) hFa hFb hcases
  exact .of_intertwines E fun a a' c c' κ hκ hn => hE (a, c) (a', c') _ _ hn.actionMatrix_comm
    stateMatrix_supported
    (hκ.small_of_isBigon (hz a c).1 (hz a' c').1 (endPoint_notMem_bigonPoints p q))
    (hκ.actionMatrix_lift (hz a c).2 (hz a' c').2 (pointMap_endPoint f r z))

/-- **A triangle move** gives equivalences of all cubes that keep degree and height and commute
with all actions. -/
theorem naturallyEquivalent_of_triangle {p q s : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1)
    (hqs : q.1 ≠ s.1) (hps : p.1 ≠ s.1) (h₁ : D.edge (Sum.inl (D.toRaw.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.toRaw.rot q)) = Sum.inl s)
    (h₃ : D.edge (Sum.inl (D.toRaw.rot s)) = Sum.inl p)
    (hop : D.toRaw.isOver p = true) (hos : D.toRaw.isOver s = false)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hl : D.loops = D'.loops)
    (hedge : ∀ d : (D.toRaw.flipTriangle p q s).Dart,
      D'.toRaw.edge
          (@RawPD.dartMap (2 * n) (2 * m) (D.toRaw.flipTriangle p q s) D'.toRaw e r d) =
        @RawPD.dartMap (2 * n) (2 * m) (D.toRaw.flipTriangle p q s) D'.toRaw e r
          ((D.toRaw.flipTriangle p q s).edge d))
    (hov : ∀ x : D.Crossing × ZMod 4,
      D'.toRaw.isOver (e x.1, x.2 + r x.1) = D.toRaw.isOver x) :
    NaturallyEquivalent D' D 0 0 := by
  have hP := fun i : Matching n × Matching m => isTrianglePair_arcCube hpq hqs hps h₁ h₂ h₃ hop
    hos hl hedge hov i.1 i.2
  obtain ⟨E, hE⟩ := CircleCube.exists_equiv_of_isTrianglePair
    (fun i : Matching n × Matching m => arcCube D i.1 i.2)
    (fun i => (arcCube D' i.1 i.2).pull e) hP
  obtain ⟨F, hF⟩ := CircleCube.exists_equiv_of_isFace_bijective
    (fun i : Matching n × Matching m => (arcCube D' i.1 i.2).pull e)
    (fun i => arcCube D' i.1 i.2) e.bijective (φ := fun _ => id)
    fun i => (arcCube D' i.1 i.2).isFace_pull e
  refine .of_intertwines_zero (fun i => (F i).trans (E i).symm) fun a a' c c' κ hκ hn => ?_
  let i : Matching n × Matching m := (a, c)
  let i' : Matching n × Matching m := (a', c')
  let M₀ : Matrix ((arcCube D' i.1 i.2).pull e).Gen ((arcCube D' i'.1 i'.2).pull e).Gen ℤ :=
    stateMatrix κ D' fun t : D.State => t ∘ e.symm
  have hFI : LabelledHtpyEquiv.Intertwines (F i) (F i') (actionMatrix κ D') M₀ :=
    hF i i' _ M₀ stateMatrix_supported fun w w' x y hx hy =>
      hκ.stateMatrix_lift (D := D') (D' := D') (σ := fun t : D.State => t ∘ e.symm) (σ' := id)
        ((arcCube D' i.1 i.2).isFace_pull e) ((arcCube D' i'.1 i'.2).isFace_pull e)
        (fun _ => rfl) hx hy
  have hEI : LabelledHtpyEquiv.Intertwines (E i) (E i') (actionMatrix κ D) M₀ :=
    hE i i' _ M₀ hn.actionMatrix_comm
      (hn.stateMatrix_comm (e := e) (fun t c hc => by simpa using hc)
        fun t c => KhovanovR3.update_comp_equiv_symm e t c true)
      stateMatrix_supported stateMatrix_supported
      (hκ.small_of_isTriangleCube (σ := id) (hP i).tri (hP i').tri
        (endPoint_notMem_trianglePoints p q s))
      (hκ.small_of_isTriangleCube (σ := fun t : D.State => t ∘ e.symm) (hP i).tri' (hP i').tri'
        (endPoint_notMem_trianglePoints _ _ _))
      fun _ _ _ _ _ _ hx hy => hκ.partner_of_flipPoint hl hpq hqs.symm hx hy
  exact hFI.trans hEI.symm

end KhovanovArc
