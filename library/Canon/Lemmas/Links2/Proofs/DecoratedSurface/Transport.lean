import Canon.Lemmas.Links2.Proofs.DecoratedSurface.Relabelling

/-!
# Transport of decorations

The proofs carry the decorations of a decorated surface along a diffeomorphism to another surface.
This is the official transport, and the relabelling onto the new surface is the official
diffeomorphism.

## Main results

* `Published2.Links.DecoratedSurface.ofOther_transport`: the two transports.
* `Published2.Links.DecoratedSurface.relabellingEquiv_ofTransport`: the two diffeomorphisms.
-/

open AlgebraicTopology SharedLemmasB.DecoratedSurface BordismB CGP Set
open scoped Manifold ContDiff

namespace Published2.Links.DecoratedSurface

variable {r : ℕ}

/-- Official decorated surfaces with the same surface, base points, marked points and Lagrangian
subspace are equal if their classes are pulled back from each other along the identity. -/
theorem eq_of_isPullbackOn_id {M : ClosedOrientedManifold 2} {L L'} {hL hL'} (eL : L = L') {n : ℕ}
    {b : Fin n → M.carrier} {hb hb'} {m m' : Set (MarkedPoint r M)} (em : m = m')
    {hm hm' hi hi' hn hn'} {u u'}
    (h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (id : M.carrier → M.carrier) u u') {hu hu'} :
    (⟨⟨M, L, hL⟩, n, b, hb, m, hm, hi, hn, u, hu⟩ : CGP.DecoratedSurface r) =
      ⟨⟨M, L', hL'⟩, n, b, hb', m', hm', hi', hn', u', hu'⟩ := by
  subst eL em
  obtain ⟨ι, hι, hv, rfl⟩ := h
  obtain rfl : ι = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hv x)
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ u'
  congr 1

/-- Official diffeomorphisms of decorated surfaces onto equal surfaces are equal if they have the
same values. -/
theorem heq_diffeo {A B B' : CGP.DecoratedSurface r} (h : B = B')
    {F : Published2.DecoratedSurface.Diffeo A B} {F' : Published2.DecoratedSurface.Diffeo A B'}
    (hF : ∀ x, F.toDiffeomorph x ≍ F'.toDiffeomorph x) : F ≍ F' := by
  subst h
  obtain ⟨f, _⟩ := F
  obtain ⟨f', _⟩ := F'
  obtain rfl : f = f' := Diffeomorph.ext fun x => eq_of_heq (hF x)
  rfl

variable [r.AtLeastTwo] (S : Canon.DecoratedSurface r) {X : Canon.ClosedOrientedManifold 2}
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.carrier)
  (hf : Canon.IsOrientationPreserving S.surface.orientation X.orientation f)

/-- **The transport of the proofs is the official transport.** For every decorated surface of the
proofs and every orientation-preserving diffeomorphism, the surface with the decorations carried
along the diffeomorphism is the same. -/
theorem ofOther_transport : ofOther (S.transport f hf) =
    Published2.DecoratedSurface.transport (ofOther S) (M := ClosedOrientedManifold.ofOther X) f
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf) := by
  let F := toDiffeo (Canon.DecoratedSurface.Relabelling.ofTransport S f hf)
  refine (eq_of_isPullbackOn_id F.carriesDecorations.comap_lagrangian
    F.carriesDecorations.image_marks ?_).symm
  have h := (Published2.DecoratedSurface.isPullbackOn_symm_transport (ofOther S)
    (M := ClosedOrientedManifold.ofOther X) f ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      hf)).trans F.carriesDecorations.isPullbackOn
  have e : F.toDiffeomorph ∘ f.symm = id := funext f.apply_symm_apply
  exact e ▸ h

/-- **The relabelling onto the transport is the official diffeomorphism onto the transport**, for
every decorated surface of the proofs and every orientation-preserving diffeomorphism. The targets
of the two are equal by `Published2.Links.DecoratedSurface.ofOther_transport`. -/
theorem relabellingEquiv_ofTransport :
    relabellingEquiv S (S.transport f hf) (.ofTransport S f hf) ≍
      Published2.DecoratedSurface.toTransport (ofOther S) (M := ClosedOrientedManifold.ofOther X) f
        ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf) :=
  heq_diffeo (ofOther_transport S f hf) fun _ => HEq.rfl

end Published2.Links.DecoratedSurface
