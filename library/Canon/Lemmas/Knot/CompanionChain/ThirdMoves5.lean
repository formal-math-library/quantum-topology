/-
Checked moves of the stretch between the second and the third slide, file 5.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates1

/-!
# Checked moves of the stretch between the second and the third slide, file 5

## Main results

* `Knot.CompanionChain.third_run5`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 5 of the stretch between the second and the third slide. -/
def thirdSteps5 : List Step := [
  .insert 3 0 (vertex 27109799346 72589399528 (-420000793)), .delete 3 9,
  .insert 3 1 (vertex 27557200851 73036800248 (-2514299444)),
  .insert 2 4 (vertex 27557200000 73036800000 (-2514300000)),
  .insert 3 3 (vertex 60706800056 97911000540 (-24914000839)),
  .insert 3 8 (vertex 27501275341 72980874069 (-2252512626)),
  .insert 3 2 (vertex 51704200316 92533517884 (-26436769137)),
  .insert 3 0 (vertex 30776800122 75636361674 (-5703963050)),
  .insert 3 1 (vertex 33996399272 78235925064 (-8893625683)),
  .insert 3 1 (vertex 50094399431 91233737245 (-24841938282)),
  .insert 3 0 (vertex 46874799243 88634175588 (-21652275285)),
  .insert 3 0 (vertex 40435599554 83435050859 (-15272949750)),
  .insert 3 5 (vertex 53314000515 93833299440 (-28031599215)), .delete 3 18, .delete 3 1,
  .delete 3 15, .insert 3 0 (vertex 53314000348 93833299288 (-28031600666)), .delete 3 1,
  .delete 3 0, .delete 3 13, .insert 3 0 (vertex 53313999606 93833300313 (-28031601016)),
  .delete 3 1, .delete 3 0, .delete 3 11,
  .insert 3 0 (vertex 53314000225 93833299972 (-28031598876)), .delete 3 1,
  .insert 3 6 (vertex 27445349472 72924949200 (-1990725284)),
  .insert 3 0 (vertex 27333499122 72813099607 (-1467150272)),
  .insert 3 4 (vertex 27557200900 73036799643 (-2514299689)), .delete 3 14, .delete 3 1,
  .delete 3 11, .insert 3 0 (vertex 27557200016 73036799065 (-2514300410)), .delete 3 1,
  .delete 3 0, .delete 3 9, .insert 3 0 (vertex 27557199108 73036799873 (-2514300524)),
  .delete 3 1, .delete 3 0, .delete 3 7,
  .insert 3 0 (vertex 27557199206 73036799393 (-2514293292)), .delete 3 1,
  .insert 3 7 (vertex 27109800324 72589400295 (-420004905)), .delete 3 8,
  .insert 3 7 (vertex 975 54000000226 10000000681), .delete 3 8,
  .insert 3 0 (vertex 27329400151 72809000179 379799467), .delete 3 8,
  .insert 3 1 (vertex 26963200563 72442799174 16888815595591),
  .insert 2 5 (vertex 26963200000 72442800000 16888815600000),
  .insert 3 1 (vertex 13481600985 63221399829 8449407799999),
  .insert 3 2 (vertex 815 54000000582 10000000731), .delete 3 10, .delete 3 1, .delete 3 7,
  .insert 3 0 (vertex 26963200563 72442799174 16888815595593), .delete 3 8,
  .insert 3 0 (vertex 27329400151 72809000179 379799627), .delete 3 8,
  .insert 3 3 (vertex 815 54000000582 10000000693), .delete 3 8,
  .insert 2 2 (vertex 26963300000 72442800000 (-2206900000)),
  .insert 3 1 (vertex 26963299382 72442800787 (-2206899926)),
  .insert 3 4 (vertex 53314000246 93833299984 (-28031598867)), .delete 3 9,
  .insert 3 0 (vertex 27557199603 73036799082 (-353198106)),
  .insert 2 3 (vertex 27557200000 73036800000 (-353200000)),
  .insert 3 1 (vertex 27557199603 73036799082 (-353198105)), .delete 3 10,
  .insert 3 3 (vertex 82885199154 110144099457 (-15561198745)), .delete 3 10,
  .insert 3 9 (vertex 27557199464 73036799156 (-353198852)), .delete 3 10, .delete 3 1,
  .delete 2 1, .insert 3 2 (vertex 27557199293 73036800707 16888815549484), .delete 3 9,
  .insert 3 8 (vertex 27557199275 73036799311 (-353200000)), .delete 3 9, .delete 3 1, .delete 2 0,
  .insert 3 1 (vertex 27557199293 73036800707 16888815549492), .delete 3 8,
  .insert 3 3 (vertex 26963200923 72442800381 16888815599076), .delete 3 8,
  .insert 3 7 (vertex 27557199279 73036799307 16888815599000), .delete 3 8, .delete 2 1,
  .delete 3 1, .insert 3 1 (vertex 26963200706 72442800706 16888815599000), .delete 3 7,
  .insert 3 3 (vertex 26963299293 72442800707 (-2206900000)), .delete 3 7,
  .insert 3 6 (vertex 26963200707 72442800707 16888815599000), .delete 3 7, .delete 3 1,
  .delete 2 1, .insert 3 3 (vertex 27557199272 73036799315 (-2514298570)), .delete 3 6,
  .delete 3 5, .delete 2 1, .insert 3 0 (vertex 26963299292 72442800707 (-2206900000)),
  .delete 3 5, .delete 3 2, .delete 2 1, .insert 1 1 (vertex 27239000000 72718600000 (-74100000)),
  .insert 1 0 (vertex 27239000000 72718600000 482537600000),
  .insert 1 39 (vertex 27233700000 72713300000 (-75900000)),
  .insert 1 1 (vertex 27233700000 72713300000 482537600000),
  .insert 1 101 (vertex 27228400000 72708000000 (-75900000)),
  .insert 1 1 (vertex 27228400000 72708000000 482537600000),
  .insert 1 44 (vertex 27223100000 72702700000 (-80700000)),
  .insert 1 1 (vertex 27223100000 72702700000 482537600000),
  .insert 1 47 (vertex 27217800000 72697400000 (-83900000)),
  .insert 1 0 (vertex 27217800000 72697400000 482537600000),
  .insert 1 105 (vertex 27212500000 72692100000 (-86400000)),
  .insert 1 0 (vertex 27212500000 72692100000 482537600000),
  .insert 1 101 (vertex 48686600000 28612100000 5562064481268500000), .delete 1 1,
  .insert 1 130 (vertex (-16171400000) (-19025600000) (-176415957200000)), .delete 1 1,
  .insert 1 111 (vertex 27458200000 72581400000 (-1005286600000)), .delete 1 1,
  .insert 1 66 (vertex 804208100000 1538867700000 626610557900000)]

/-- The moves of part 5 are checked. -/
theorem third_run5 :
    run thirdSteps5 third4 =
      some third5 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
