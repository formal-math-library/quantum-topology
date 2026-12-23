/-
Lemmas only: sampled layouts from families of squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled

/-!
# Sampled layouts from families

Signs at edges, passes of tongues and free squares do not depend on the indices of a family of
squares.  So a layout whose squares are listed once by a family is sampled when the family has the
fields of a sampled chain and the closed cubes fill regions and meet every square.

## Main results

* `FloerLinks.Detection.isSoleFreeAt_comp`, `FloerLinks.Detection.tonguePasses_comp`
* `FloerLinks.Lattice.Layout.IsSampledAt.of_family`
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection


variable {ι κ : Type*} (σ : ι ≃ κ) (sq : κ → Square) (τ : κ → ℤˣ)

/-- The sectors that see one sign do not depend on the indices. -/
theorem seesOneSign_comp (v : Vertex) (o : FloerLinks.Lattice.Octant) :
    SeesOneSign (sq ∘ σ) (τ ∘ σ) v o ↔ SeesOneSign sq τ v o := by
  simp only [SeesOneSign, σ.surjective.range_comp]
  refine exists_congr fun b => forall_congr' fun o' => forall_congr' fun p => ?_
  exact ⟨fun h t => by simpa using h (σ.symm t), fun h t => h (σ t)⟩

/-- Sole free squares do not depend on the indices. -/
theorem isSoleFreeAt_comp (t : ι) (v : Vertex) :
    IsSoleFreeAt (sq ∘ σ) (τ ∘ σ) t v ↔ IsSoleFreeAt sq τ (σ t) v := by
  simp only [IsSoleFreeAt, seesOneSign_comp, σ.surjective.range_comp, Function.comp_apply]

/-- Passes of tongues do not depend on the indices. -/
theorem tonguePasses_comp (S : Finset Vertex) (next : Equiv.Perm Vertex) (t t' : ι) :
    TonguePasses S next (sq ∘ σ) (τ ∘ σ) t t' ↔ TonguePasses S next sq τ (σ t) (σ t') := by
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h r hr => (congrArg σ (h (σ.symm r) (by simpa [edgeSign] using hr))).symm.trans
    (by simp) |>.symm, fun h r hr => σ.injective (h (σ r) hr)⟩

end FloerLinks.Detection

open FloerLinks.Detection (edgeSign TonguePasses IsSoleFreeAt SeesOneSign squareVertices)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

open Classical in
/-- **A layout listed by a family with the fields of a sampled chain is sampled.** -/
theorem IsSampledAt.of_family {ι : Type*} [Fintype ι] (sq : ι → Square) (τ : ι → ℤˣ) (lev : ι → ℕ)
    (hinj : Function.Injective sq) (hrange : Set.range sq = L.sheets)
    (hτ : τ = fun t => L.orientation (sq t)) (hlev : lev = fun t => L.level (sq t))
    (regions : ∀ c c', SameRegion L.sheets c c' → c ∈ K → c' ∈ K)
    (side : ∀ s : L.squares, ∃ up, (s : Square).cubeOn up ∈ K)
    (curve : IsCurve S next)
    (boundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
      curveChain S next u v)
    (knot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (edges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e)
    (flat : ∀ u v r r' e, curveChain S next u v = 0 → edgeSign sq τ r u v ≠ 0 →
      edgeSign sq τ r' u v = -edgeSign sq τ r u v → lev r = lev r' →
        edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' → (sq r).plane = (sq r').plane)
    (free : ∀ t v, v ∈ squareVertices (sq t) → v ∉ S → ∃ r, IsSoleFreeAt sq τ r v)
    (onCurve : ∀ v ∈ S, ∀ o p, IsExposed (Set.range sq) v o p → ¬SeesOneSign sq τ v o)
    (reach : ∀ t, ∃ r u v, curveChain S next u v ≠ 0 ∧ edgeSign sq τ r u v ≠ 0 ∧
      ReflTransGen (TonguePasses S next sq τ) r t) :
    L.IsSampledAt K S next := by
  subst hτ hlev
  have hmem : ∀ t, sq t ∈ L.squares := fun t =>
    show sq t ∈ L.sheets from hrange ▸ Set.mem_range_self t
  obtain ⟨σ, hσ⟩ : ∃ σ : ι ≃ L.squares, ∀ t, ((σ t : L.squares) : Square) = sq t :=
    ⟨Equiv.ofBijective (fun t => ⟨sq t, hmem t⟩)
      ⟨fun a b e => hinj (congrArg Subtype.val e), fun s => by
        obtain ⟨t, ht⟩ : (s : Square) ∈ Set.range sq := hrange ▸ s.2
        exact ⟨t, Subtype.ext ht⟩⟩, fun _ => rfl⟩
  obtain rfl : sq = (fun t : L.squares => (t : Square)) ∘ σ := funext fun t => (hσ t).symm
  refine ⟨regions, side, curve, fun u v => ?_, fun u v hc => ?_, fun u v t hc ht => ?_,
    fun u v r r' e => ?_, fun t v ht hv => ?_, fun v hv o p hp => ?_, fun t => ?_⟩
  · rw [← boundary u v, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort L.squares,
      ← σ.sum_comp]
    rfl
  · obtain ⟨t₀, t₁, h₀, h₁, e₀, e₁, hall⟩ := knot u v hc
    refine ⟨σ t₀, σ t₁, h₀, h₁, e₀, e₁, fun t ht => ?_⟩
    obtain ⟨x, rfl⟩ := σ.surjective t
    exact (hall x ht).imp (congrArg σ) (congrArg σ)
  · obtain ⟨x, rfl⟩ := σ.surjective t
    obtain ⟨r, r', hl, hr, hr', hall⟩ := edges u v x hc ht
    refine ⟨σ r, σ r', hl, hr, hr', fun e he hne hne' => ?_⟩
    obtain ⟨y, rfl⟩ := σ.surjective e
    obtain ⟨hlt, hthree⟩ := hall y he (fun e => hne (e ▸ rfl)) fun e => hne' (e ▸ rfl)
    refine ⟨hlt, fun e' he' => ?_⟩
    obtain ⟨z, rfl⟩ := σ.surjective e'
    exact (hthree z he').imp (congrArg σ) (Or.imp (congrArg σ) (congrArg σ))
  · obtain ⟨x, rfl⟩ := σ.surjective r
    obtain ⟨x', rfl⟩ := σ.surjective r'
    obtain ⟨y, rfl⟩ := σ.surjective e
    exact fun hc hr hr' hl he hne hne' => flat u v x x' y hc hr hr' hl he
      (fun h => hne (h ▸ rfl)) fun h => hne' (h ▸ rfl)
  · obtain ⟨x, rfl⟩ := σ.surjective t
    obtain ⟨r, hr⟩ := free x v ht hv
    exact ⟨σ r, (Detection.isSoleFreeAt_comp σ (fun t : L.squares => (t : Square))
      (fun t : L.squares => L.orientation t) r v).1 hr⟩
  · exact fun h => onCurve v hv o p (hrange.symm ▸ hp)
      ((Detection.seesOneSign_comp σ (fun t : L.squares => (t : Square))
        (fun t : L.squares => L.orientation t) v o).2 h)
  · obtain ⟨x, rfl⟩ := σ.surjective t
    obtain ⟨r, u, v, hc, hr, hpath⟩ := reach x
    exact ⟨σ r, u, v, hc, hr, hpath.lift σ fun a b hab =>
      (Detection.tonguePasses_comp σ (fun t : L.squares => (t : Square))
        (fun t : L.squares => L.orientation t) S next a b).1 hab⟩

end FloerLinks.Lattice.Layout
