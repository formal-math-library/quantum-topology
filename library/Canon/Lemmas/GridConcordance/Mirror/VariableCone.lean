/-
Setting a null-homotopic variable to zero in a graded filtered complex over the field of two
elements.
-/
import Canon.Lemmas.GridConcordance.Invariance.LevelQuasiIso
import Mathlib.Algebra.Module.ZMod

/-!
# The cone of a null-homotopic variable

In a graded filtered complex over the field with two elements let `u` be injective of bidegree
`(-2, -1)` and let `h` be a homotopy of `u` to zero of bidegree `(-1, -1)`.  If `π` identifies the
quotient by `u` with a second complex, then `(b, a) ↦ π (b + h a)` is bijective on the homology
of every level and degree, from the sum of the first complex and its copy shifted by `(-1, -1)`
to the second.

## Main results

* `GridConcordance.IsLevelQuasiIso.prodShift`: two copies, one shifted.
* `GridConcordance.isLevelQuasiIso_variableCone`: the cone of the variable.
-/

namespace GridConcordance

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod 2) V] [Module (ZMod 2) W]
  {g L : ℤ → Submodule (ZMod 2) V} {g' L' : ℤ → Submodule (ZMod 2) W} {d : V →ₗ[ZMod 2] V}
  {d' : W →ₗ[ZMod 2] W}

/-- The sum of a level quasi-isomorphism with its copy shifted by `(-1, -1)`. -/
theorem IsLevelQuasiIso.prodShift {gA LA : ℤ → AddSubgroup V} {dA : V →ₗ[ZMod 2] V}
    {gB LB : ℤ → AddSubgroup W} {dB : W →ₗ[ZMod 2] W} {φ : V →ₗ[ZMod 2] W}
    (h : IsLevelQuasiIso gA LA dA.toAddMonoidHom gB LB dB.toAddMonoidHom φ.toAddMonoidHom) :
    IsLevelQuasiIso (fun e => (gA e).prod (gA (e + 1))) (fun s => (LA s).prod (LA (s + 1)))
      (dA.prodMap dA).toAddMonoidHom (fun e => (gB e).prod (gB (e + 1)))
      (fun s => (LB s).prod (LB (s + 1))) (dB.prodMap dB).toAddMonoidHom
      (φ.prodMap φ).toAddMonoidHom where
  map_grade _ _ ha := ⟨h.map_grade _ _ ha.1, h.map_grade _ _ ha.2⟩
  map_level _ _ ha := ⟨h.map_level _ _ ha.1, h.map_level _ _ ha.2⟩
  map_d a := Prod.ext (h.map_d a.1) (h.map_d a.2)
  injective s e a ha hae hda := by
    rintro ⟨b, hb, hbe, hdb⟩
    obtain ⟨x, hx, hxe, hdx⟩ := h.injective s e _ ha.1 hae.1 (congrArg Prod.fst hda)
      ⟨_, hb.1, hbe.1, congrArg Prod.fst hdb⟩
    obtain ⟨y, hy, hye, hdy⟩ := h.injective (s + 1) (e + 1) _ ha.2 hae.2 (congrArg Prod.snd hda)
      ⟨_, hb.2, hbe.2, congrArg Prod.snd hdb⟩
    exact ⟨(x, y), ⟨hx, hy⟩, ⟨hxe, hye⟩, Prod.ext hdx hdy⟩
  surjective s e b hb hbe hdb := by
    obtain ⟨x, hx, hxe, hdx, x', hx', hxe', hdx'⟩ :=
      h.surjective s e _ hb.1 hbe.1 (congrArg Prod.fst hdb)
    obtain ⟨y, hy, hye, hdy, y', hy', hye', hdy'⟩ :=
      h.surjective (s + 1) (e + 1) _ hb.2 hbe.2 (congrArg Prod.snd hdb)
    exact ⟨(x, y), ⟨hx, hy⟩, ⟨hxe, hye⟩, Prod.ext hdx hdy, (x', y'), ⟨hx', hy'⟩, ⟨hxe', hye'⟩,
      Prod.ext hdx' hdy'⟩

/-- **The cone of a null-homotopic variable.**  If `u` is the multiplication by a variable that
is homotopic to zero by `h` and `π` is the reduction modulo this variable, then
`(b, a) ↦ π (b + h a)` is bijective on the homology of every level and degree. -/
theorem isLevelQuasiIso_variableCone (u h : V →ₗ[ZMod 2] V) (π : V →ₗ[ZMod 2] W)
    (hdd : ∀ v, d (d v) = 0) (hdg : ∀ e, ∀ v ∈ g e, d v ∈ g (e - 1))
    (hdL : ∀ s, ∀ v ∈ L s, d v ∈ L s) (hπg : ∀ e, ∀ v ∈ g e, π v ∈ g' e)
    (hπL : ∀ s, ∀ v ∈ L s, π v ∈ L' s)
    (hsurj : ∀ e s w, w ∈ g' e → w ∈ L' s → ∃ v, v ∈ g e ∧ v ∈ L s ∧ π v = w)
    (hker : ∀ e s v, v ∈ g e → v ∈ L s → π v = 0 →
      ∃ a, a ∈ g (e + 2) ∧ a ∈ L (s + 1) ∧ u a = v)
    (hui : Function.Injective u) (hπd : ∀ v, π (d v) = d' (π v)) (hud : ∀ v, u (d v) = d (u v))
    (hhg : ∀ e, ∀ a ∈ g (e + 1), h a ∈ g e) (hhL : ∀ s, ∀ a ∈ L (s + 1), h a ∈ L s)
    (hhtp : ∀ e, ∀ a ∈ g e, d (h a) + h (d a) = u a)
    (hπhtp : ∀ a, π (d (h a) + h (d a)) = 0) :
    IsLevelQuasiIso (fun e => (g e).toAddSubgroup.prod (g (e + 1)).toAddSubgroup)
      (fun s => (L s).toAddSubgroup.prod (L (s + 1)).toAddSubgroup)
      (d.prodMap d).toAddMonoidHom (fun e => (g' e).toAddSubgroup) (fun s => (L' s).toAddSubgroup)
      d'.toAddMonoidHom
      (π ∘ₗ (LinearMap.fst (ZMod 2) V V + h ∘ₗ LinearMap.snd (ZMod 2) V V)).toAddMonoidHom where
  map_grade e v hv := hπg e _ (add_mem hv.1 (hhg e _ hv.2))
  map_level s v hv := hπL s _ (add_mem hv.1 (hhL s _ hv.2))
  map_d v := by
    have h2 := hπhtp v.2
    rw [map_add, ← ZModModule.sub_eq_add, sub_eq_zero] at h2
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prodMap_apply]
    rw [map_add π, ← h2, hπd, hπd, ← map_add d', ← map_add π]
  injective s e v hv hve hdv := by
    obtain ⟨b, a⟩ := v
    rintro ⟨w, hw, hwe, hdw⟩
    obtain ⟨c, hce, hc, rfl⟩ := hsurj _ _ w hwe hw
    have hdb : d b = 0 := congrArg Prod.fst hdv
    have hda : d a = 0 := congrArg Prod.snd hdv
    have hdce : d c ∈ g e := by simpa using hdg _ c hce
    have h0 : π (b + h a + d c) = 0 := by
      rw [map_add, hπd]
      exact (congrArg _ hdw).trans (ZModModule.add_self _)
    obtain ⟨a', hae', ha', he⟩ := hker e s _
      (add_mem (add_mem hve.1 (hhg e _ hve.2)) hdce)
      (add_mem (add_mem hv.1 (hhL s _ hv.2)) (hdL s c hc)) h0
    -- the second coordinate bounds `a'`
    have hha : d a' = a := hui <| by
      rw [hud, he, map_add, map_add, hdd, hdb, zero_add, add_zero]
      simpa [hda] using hhtp _ a hve.2
    rw [show e + 2 = e + 1 + 1 by ring] at hae'
    refine ⟨(c + h a', a'), ⟨add_mem hc (hhL s _ ha'), ha'⟩,
      ⟨add_mem hce (hhg _ _ hae'), hae'⟩, Prod.ext ?_ hha⟩
    change d (c + h a') = b
    rw [map_add, eq_sub_of_add_eq (hhtp _ _ hae'), hha, he, ZModModule.sub_eq_add,
      show d c + (b + h a + d c + h a) = b + (h a + h a) + (d c + d c) by abel,
      ZModModule.add_self, ZModModule.add_self, add_zero, add_zero]
  surjective s e w hw hwe hdw := by
    obtain ⟨c, hce, hc, rfl⟩ := hsurj _ _ w hwe hw
    obtain ⟨a, hae, ha, he⟩ :=
      hker (e - 1) s (d c) (hdg e c hce) (hdL s c hc) (by rw [hπd]; exact hdw)
    rw [show e - 1 + 2 = e + 1 by ring] at hae
    have hda : d a = 0 := hui (by rw [hud, he, hdd, map_zero])
    have hdb : d (c + h a) = 0 := by
      have h1 := hhtp _ a hae
      rw [hda, map_zero, add_zero, he] at h1
      rw [map_add, h1, ZModModule.add_self]
    refine ⟨(c + h a, a), ⟨add_mem hc (hhL s a ha), ha⟩, ⟨add_mem hce (hhg e a hae), hae⟩,
      Prod.ext hdb hda, 0, zero_mem _, zero_mem _, ?_⟩
    simp only [LinearMap.toAddMonoidHom_coe, map_zero, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
    rw [add_assoc c, ZModModule.add_self, add_zero, sub_self]

end GridConcordance
